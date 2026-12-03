/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel Small-Order Planar UDG Census Verifier Core (`Init`-Only, Zero Mathlib)

Zero-Mathlib (`Init`-only) pure-`Nat` / pure-`Bool` certificate types and kernel-reducible
verifiers closing the `n ≤ 9` `{K₄, K₂,₃, W₅}`-free planar unit-distance graph census (`E1`):

* `Rows9`: `9`-row adjacency bitmask representation (`< 2^9` per row) for graphs of order `n ≤ 9`.
* `RepTree`: balanced binary lookup tree (`depth ≤ 10`) avoiding deep `List` recursion.
* `AugCert`: explicit witness decision tree certifying that every `{K₄, K₂,₃, W₅}`-free
  maximum-degree augmentation of a canonical `(n - 1)`-vertex representative with `δ ≥ md`
  is either refuted by an explicit `K₄`, `K₂,₃`, `W₅`, minimum-degree, or maximum-degree
  witness, or is explicitly isomorphic (`Perm9`) to a canonical `n`-vertex representative.
* `ClassCert`: explicit per-representative classification at `n = 8` (`602` reps) and `n = 9`
  (`331` reps) into `deg < 3` (`n = 8` only), proper `3`-coloring, rational primal cover of
  weight `≤ 7 / 2`, or explicit isomorphism to `G₈*` / `G₉*`.

Every verification chunk in `E1CertReps`, `E1CertSmall`, `E1CertN7`, `E1CertN8A`–`E1CertN8C`,
`E1CertN9A`–`E1CertN9D`, and `E1CertClass` is discharged directly by kernel `rfl`
(`0 sorry`, `0 native_decide`, default `maxHeartbeats` and `maxRecDepth`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson.E1Cert

/-- Powers of `2` for vertex indices `0..8` (`512` for `≥ 9`). -/
@[inline] def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | _ => 512

/-- Pure kernel-arithmetic bit test `bit u of m` using GMP `Nat.div`/`Nat.mod`/`Nat.beq`. -/
@[inline] def hasBit (m u : Nat) : Bool :=
  Nat.beq ((m / pow2 u) % 2) 1

/-- Direct `Bool` equality avoiding typeclass dispatch during kernel `rfl`. -/
@[inline] def beqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

/-- `9`-row adjacency bitmask storage for graphs on `n ≤ 9` vertices. -/
structure Rows9 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  r6 : Nat
  r7 : Nat
  r8 : Nat

@[inline] def rowAt (g : Rows9) : Nat → Nat
  | 0 => g.r0
  | 1 => g.r1
  | 2 => g.r2
  | 3 => g.r3
  | 4 => g.r4
  | 5 => g.r5
  | 6 => g.r6
  | 7 => g.r7
  | 8 => g.r8
  | _ => 0

@[inline] def adjBit (g : Rows9) (u v : Nat) : Bool :=
  hasBit (rowAt g u) v

/-- `9`-entry vertex map / coloring vector for orders `n ≤ 9`. -/
structure Perm9 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat

@[inline] def permAt (p : Perm9) : Nat → Nat
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | 3 => p.p3
  | 4 => p.p4
  | 5 => p.p5
  | 6 => p.p6
  | 7 => p.p7
  | 8 => p.p8
  | _ => 0

/-- Balanced binary lookup tree (`O(log N)` depth) for representatives and certificates. -/
inductive RepTree (α : Type) where
  | leaf (val : α)
  | node (leftSize : Nat) (l r : RepTree α)

def RepTree.get {α : Type} : RepTree α → Nat → α
  | .leaf v, _ => v
  | .node k l r, i => if Nat.blt i k then l.get i else r.get (i - k)

/-- Check `p 0 && p 1 && ... && p (n - 1)` by structural recursion on `n`. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allLt p k && p k

/-- Count neighbors of `u` among `0 .. k - 1` in `g`. -/
def degRowsAux (g : Rows9) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => degRowsAux g u k + (if adjBit g u k then 1 else 0)

@[inline] def degRows (g : Rows9) (n u : Nat) : Nat :=
  degRowsAux g u n

/-- Check irreflexivity and symmetry of `g` on `0 .. n - 1`. -/
def isValidRows (n : Nat) (g : Rows9) : Bool :=
  allLt (fun i =>
    !adjBit g i i &&
    allLt (fun j => beqBool (adjBit g i j) (adjBit g j i)) n
  ) n

/-- Check that `permAt p` is an injective map `0 .. n - 1 → 0 .. n - 1` (hence a bijection). -/
def checkPermBijection (n : Nat) (p : Perm9) : Bool :=
  allLt (fun i =>
    Nat.blt (permAt p i) n &&
    allLt (fun j => !Nat.beq (permAt p i) (permAt p j)) i
  ) n

/-- Adjacency of extending `w`-vertex graph `g` by vertex `w` with neighborhood bitmask `mask`. -/
@[inline] def adjExt (g : Rows9) (w mask u v : Nat) : Bool :=
  if Nat.blt u w then
    if Nat.blt v w then adjBit g u v
    else Nat.beq v w && hasBit mask u
  else
    Nat.beq u w && Nat.blt v w && hasBit mask v

/-- Check that `p` is a graph isomorphism from `extend(g, w, inMask)` to `target` on `w + 1` vertices. -/
def checkExtIso (w : Nat) (g : Rows9) (inMask : Nat) (target : Rows9) (p : Perm9) : Bool :=
  checkPermBijection (w + 1) p &&
  allLt (fun i =>
    allLt (fun j =>
      beqBool (adjExt g w inMask i j) (adjBit target (permAt p i) (permAt p j))
    ) i
  ) (w + 1)

/-- Check that `p` is a graph isomorphism from `g` to `target` on `n` vertices. -/
def checkGraphIso (n : Nat) (g target : Rows9) (p : Perm9) : Bool :=
  checkPermBijection n p &&
  allLt (fun i =>
    allLt (fun j =>
      beqBool (adjBit g i j) (adjBit target (permAt p i) (permAt p j))
    ) i
  ) n

/-- Check pairwise distinctness of five rim vertices for a `W₅` witness. -/
@[inline] def allDistinct5 (r0 r1 r2 r3 r4 : Nat) : Bool :=
  !Nat.beq r0 r1 && !Nat.beq r0 r2 && !Nat.beq r0 r3 && !Nat.beq r0 r4 &&
  !Nat.beq r1 r2 && !Nat.beq r1 r3 && !Nat.beq r1 r4 &&
  !Nat.beq r2 r3 && !Nat.beq r2 r4 &&
  !Nat.beq r3 r4

/-- Explicit witness decision tree covering all `2^w` neighborhood masks for a parent graph `g`. -/
inductive AugCert where
  | wDegLow
  | notMax (u : Nat)
  | k4 (a b c : Nat)
  | k23Side3 (a b x y : Nat)
  | k23Side2 (x a b c : Nat)
  | w5 (hub r0 r1 r2 r3 r4 : Nat)
  | iso (target : Nat) (p : Perm9)
  | force (v : Nat) (next : AugCert)
  | split (v : Nat) (yes no : AugCert)

/-- Pure-kernel checker for an `AugCert` node under partial mask `(inMask, outMask, outCnt)`. -/
def checkAugCert (w md : Nat) (g : Rows9) (repsCurr : RepTree Rows9) (countCurr : Nat) :
    AugCert → Nat → Nat → Nat → Bool
  | .wDegLow, _, _, outCnt =>
      Nat.blt (w - outCnt) md
  | .notMax u, inMask, _, outCnt =>
      Nat.blt u w &&
      Nat.blt (w - outCnt) (degRows g w u + (if hasBit inMask u then 1 else 0))
  | .k4 a b c, inMask, _, _ =>
      Nat.blt a w && Nat.blt b w && Nat.blt c w &&
      hasBit inMask a && hasBit inMask b && hasBit inMask c &&
      adjBit g a b && adjBit g a c && adjBit g b c
  | .k23Side3 a b x y, inMask, _, _ =>
      Nat.blt a w && Nat.blt b w && Nat.blt x w && Nat.blt y w &&
      !Nat.beq a b && !Nat.beq x y &&
      hasBit inMask a && hasBit inMask b &&
      adjBit g a x && adjBit g a y && adjBit g b x && adjBit g b y
  | .k23Side2 x a b c, inMask, _, _ =>
      Nat.blt x w && Nat.blt a w && Nat.blt b w && Nat.blt c w &&
      !Nat.beq a b && !Nat.beq a c && !Nat.beq b c &&
      hasBit inMask a && hasBit inMask b && hasBit inMask c &&
      adjBit g x a && adjBit g x b && adjBit g x c
  | .w5 h r0 r1 r2 r3 r4, inMask, _, _ =>
      Nat.ble h w && Nat.ble r0 w && Nat.ble r1 w && Nat.ble r2 w && Nat.ble r3 w && Nat.ble r4 w &&
      allDistinct5 r0 r1 r2 r3 r4 &&
      adjExt g w inMask h r0 && adjExt g w inMask h r1 && adjExt g w inMask h r2 &&
      adjExt g w inMask h r3 && adjExt g w inMask h r4 &&
      adjExt g w inMask r0 r1 && adjExt g w inMask r1 r2 && adjExt g w inMask r2 r3 &&
      adjExt g w inMask r3 r4 && adjExt g w inMask r4 r0
  | .iso target p, inMask, outMask, _ =>
      Nat.beq (inMask + outMask) (pow2 w - 1) &&
      Nat.blt target countCurr &&
      checkExtIso w g inMask (repsCurr.get target) p
  | .force v next, inMask, outMask, outCnt =>
      Nat.blt v w && !hasBit inMask v && !hasBit outMask v &&
      Nat.blt (degRows g w v) md &&
      checkAugCert w md g repsCurr countCurr next (inMask + pow2 v) outMask outCnt
  | .split v yes no, inMask, outMask, outCnt =>
      Nat.blt v w && !hasBit inMask v && !hasBit outMask v &&
      checkAugCert w md g repsCurr countCurr yes (inMask + pow2 v) outMask outCnt &&
      checkAugCert w md g repsCurr countCurr no inMask (outMask + pow2 v) (outCnt + 1)

/-- Classification certificate for each canonical representative at `n = 8` or `n = 9`. -/
inductive ClassCert where
  | degLt3 (u : Nat)
  | col3 (c : Perm9)
  | cover (den : Nat) (sets : List (Nat × Nat))
  | isoStar (p : Perm9)

def sumWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (_, wt) :: rest => wt + sumWeights rest

def coverAt (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (mask, wt) :: rest => (if hasBit mask v then wt else 0) + coverAt v rest

def maskIndep (n : Nat) (g : Rows9) (mask : Nat) : Bool :=
  allLt (fun i =>
    !hasBit mask i || allLt (fun j => !hasBit mask j || !adjBit g i j) i
  ) n

def allMasksIndep (n : Nat) (g : Rows9) : List (Nat × Nat) → Bool
  | [] => true
  | (mask, _) :: rest => maskIndep n g mask && allMasksIndep n g rest

/-- Pure-kernel checker for a `ClassCert` against representative `g` and obstruction `star`. -/
def checkClassCert (n : Nat) (g star : Rows9) : ClassCert → Bool
  | .degLt3 u =>
      Nat.blt u n && Nat.blt (degRows g n u) 3
  | .col3 c =>
      allLt (fun i =>
        Nat.blt (permAt c i) 3 &&
        allLt (fun j => !adjBit g i j || !Nat.beq (permAt c i) (permAt c j)) i
      ) n
  | .cover den sets =>
      Nat.blt 0 den &&
      Nat.ble (2 * sumWeights sets) (7 * den) &&
      allMasksIndep n g sets &&
      allLt (fun v => Nat.ble den (coverAt v sets)) n
  | .isoStar p =>
      checkGraphIso n g star p

/-- Check `isValidRows n` across indices `base .. base + len - 1` of `reps`. -/
def checkValidChunk (n : Nat) (reps : RepTree Rows9) (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkValidChunk n reps base k && isValidRows n (reps.get (base + k))

/-- Check `AugCert` chunk covering parent indices `base .. base + len - 1`. -/
def checkAugChunk (w md : Nat) (repsPrev repsCurr : RepTree Rows9) (countCurr : Nat)
    (certs : RepTree AugCert) (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      checkAugChunk w md repsPrev repsCurr countCurr certs base k &&
      checkAugCert w md (repsPrev.get (base + k)) repsCurr countCurr (certs.get k) 0 0 0

/-- Check `ClassCert` chunk covering representative indices `base .. base + len - 1`. -/
def checkClassChunk (n : Nat) (reps : RepTree Rows9) (star : Rows9)
    (certs : RepTree ClassCert) (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      checkClassChunk n reps star certs base k &&
      checkClassCert n (reps.get (base + k)) star (certs.get k)

end HadwigerNelson.E1Cert
