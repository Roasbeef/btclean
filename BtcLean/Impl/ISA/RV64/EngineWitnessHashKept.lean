import BtcLean.Impl.ISA.RV64.EngineWitnessHashPublished

/-!
  # Recover the RV64 Step frame after HASH160

  The hash calls can overwrite scratch from the stack guard through
  the saved engine pointer. The Step frame and its own link are above
  that region. The depth changes during the pop and publication.

  Checked claims:
  * The pop, allocation and SHA-256 call preserve reads in this region.
  * Both method services and the output stores respect the same bound.
  * The published state agrees there with the actual handler entry.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q : State} {x : Word}


/-- The end of the composite opcode frame is exclusive. -/
def hashScratch : Nat := (hashBase old).toNat + 296 - 0x7000

/-- Reads below the stack array are retained outside the nested
scratch region and the main stack depth. -/
def HashKept (m heap : Memory) : Prop :=
  ∀ a n, Span (prior 2) a n → DisjointRead 0x7000 hashScratch a n →
    DisjointRead (window 0 + 296) 8 a n → readLE heap a n = readLE m a n

/-- Preserving caller reads composes across two checked paths. -/
theorem HashKept.trans {next : Memory} (first : HashKept m heap)
    (last : HashKept heap next) : HashKept m next :=
  fun a n h l d => (last a n h l d).trans (first a n h l d)

private theorem subframe {y : Word} {k : Nat} (gap : DisjointRead 0x7000 hashScratch y k)
    (lo : 0x7000 ≤ x.toNat) (hi : x.toNat + n ≤ 0x7000 + hashScratch) :
    DisjointRead x n y k := by
  have part := gap.storeField (x.toNat - 0x7000) n (by omega)
  have eq : (0x7000 : Word) + word (x.toNat - 0x7000) = x := by
    change word 0x7000 + word (x.toNat - 0x7000) = x
    simp only [word, ← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [show (0x7000 : Word) + BitVec.ofNat 64 (x.toNat - 0x7000) = x from eq] at part
  exact part

/-- A write confined to the composite scratch region misses every caller read. -/
theorem HashKept.stack (frame : Framed m heap x n)
    (lo : 0x7000 ≤ x.toNat) (hi : x.toNat + n ≤ 0x7000 + hashScratch) : HashKept m heap :=
  fun _ _ _ gap _ => frame _ _ (subframe gap lo hi)

/-- The actual pop, allocation, pointer save and SHA-256 call all
retain the upper frame and the relevant engine fields. -/
theorem ShaAt.origin (start : ShaAt m i sig h signature key u) :
    ∃ q, HashRunAt m i sig h signature key q ∧ HashKept q.mem u.mem := by
  obtain ⟨t, entered, sha⟩ := start.1
  obtain ⟨q, w, run, req, _, _, _, call⟩ := entered.1
  refine ⟨q, run, HashKept.trans (heap := t.mem) ?_ ?_⟩
  · intro a n held gap depth
    have prior := held.mono (fun _ h => lt_of_lt_of_le h
      (by decide : (window 2).toNat ≤ (window 4).toNat))
    exact (call.keep prior (subframe gap (by decide) (by decide))).trans
      (req.keep (subframe gap (by decide) (by decide)) depth)
  rw [sha.memory]
  exact .stack (shaStores_framed _ _ _ _) (by decide) (by decide)

/-- An admitted method reply only changes its declared lower stack area. -/
theorem HashKept.method
    (abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) a b) :
    HashKept a.mem b.mem := by
  apply HashKept.stack (x := 0x7000) (n := writeSize) _ (by decide) (by decide)
  intro x n away
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega)), abi.2.2.2 _ (away n (by omega))]

/-- Publication changes the depth and writes entirely above the
protected region for the three header words and all digest bytes. -/
theorem HashUpdate.higher (change : HashUpdate m heap) : HashKept m heap := by
  have array : Allocated permissions (prior 2) old (window 2) 72 :=
    Before.allocate (fun _ h => h) (by decide) (by decide)
  intro a n held _ depth
  have prior := held.mono (fun _ h => lt_of_lt_of_le h
    (by decide : (window 2).toNat ≤ (window 4).toNat))
  exact change.keep (digestSpace.apart prior) depth
    ((array.apart held).storeField 48 24 (by decide))

/-- The header update and both wrapper returns are on the same
sequence of states that reached the SHA-256 primitive. -/
theorem PlacedHash.higher (place : PlacedHash b c)
    (write : WriteAt m sig signature key u back t w)
    (done : AfterWrite m sig signature key u w v)
    (ready : SumAt m sig signature key u v s)
    (sum : AfterSum m sig signature key u s out)
    (left : AfterRipemd m sig signature key out a)
    (right : AfterHash m sig signature key a b) : HashKept u.mem c.mem := by
  have sha := HashKept.stack write.1.1.1.effect (by decide) (by decide)
  have called := sha.trans (.stack write.1.2.1.effect (by decide) (by decide))
  have start := called.trans (.stack write.2.1.effect (by decide) (by decide))
  have written := start.trans (.method done.abi)
  have entered := written.trans (.stack ready.1.effect (by decide) (by decide))
  have via := (entered.trans (.method sum.abi)).trans (.stack left.frame (by decide) (by decide))
  exact (via.trans (.stack right.frame (by decide) (by decide))).trans place.2.2.2.2.higher

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
