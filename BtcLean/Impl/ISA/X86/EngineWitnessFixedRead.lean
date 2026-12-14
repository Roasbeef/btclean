import BtcLean.Impl.ISA.X86.EngineWitnessHashCall

/-!
  # The x86-64 engine configuration across DUP and HASH160

  Checked claims:
  * Fixed reads include the constructor's transaction, script headers
    and mode fields together with the reset code separator.
  * The actual counted dispatch and HASH160 call preserve all these reads.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {a b : Word} {n k : Nat}

/-- These reads exclude the mutable execution fields. The code separator
is included separately because the script switch resets it. -/
def FixedRead (a : Word) (n : Nat) : Prop :=
  LockRead (window 0) (window 1) a n ∨ (a = window 0 + 168 ∧ n = 8)

/-- Writes disjoint from both constructor objects miss every fixed read. -/
theorem FixedRead.apart (h : FixedRead a n)
    (obj : DisjointRead b k (window 0) 440) (pair : DisjointRead b k (window 1) 48) :
    DisjointRead b k a n := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.apart obj pair
  exact obj.field 168 8 (by decide)

/-- Both constructor objects protect the fixed reads during service calls. -/
theorem FixedRead.held {keep : Word → Prop} (h : FixedRead a n)
    (obj : RV64.Span keep (window 0) 440) (pair : RV64.Span keep (window 1) 48) :
    RV64.Span keep a n := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.held obj pair
  exact obj.field 168 8 (by decide)

/-- The DUP frame, stack and mutable fields miss all fixed reads. -/
theorem FixedRead.dup (h : FixedRead a n) :
    DupRead (child old) (window 0) (window 2) a n := by
  refine ⟨h.apart ?_ ?_, h.apart ?_ ?_, h.apart ?_ ?_, ?_⟩
  all_goals first | exact separate (by decide) (by decide) (by decide) | skip
  rcases h with h | ⟨rfl, rfl⟩
  · exact ⟨h.2.2.1, h.2.2.2.2⟩
  exact ⟨separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The real constructor supplies the current engine fields and both
script headers. The last code separator remains at its reset value. -/
def FromConstructor (m : Memory) (i : Nat) (sig h : List UInt8) (heap : Memory) : Prop :=
  ∃ s, Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) .unknown m 0xc000 (word sig.length)
        (word sig.length) s ∧
    LockFields (window 0) (window 1) s.mem heap ∧ readLE heap (window 0 + 168) 8 = 0

/-- Preserving each fixed read carries the same constructor witness. -/
theorem FromConstructor.after (oldFields : FromConstructor m i sig h left)
    (kept : ∀ a n, FixedRead a n → readLE heap a n = readLE left a n) :
    FromConstructor m i sig h heap := by
  obtain ⟨s, ret, fields, reset⟩ := oldFields
  exact ⟨s, ret, fun a n h => (kept a n (.inl h)).trans (fields a n h),
    (kept _ _ (.inr ⟨rfl, rfl⟩)).trans reset⟩

/-- A counted dispatch changes the tokenizer, the operation count and
local stack slots, leaving the fixed fields and both headers intact. -/
theorem FixedRead.counted {bp ra g data index cap pos d count ordinal byte bytes}
    (h : FixedRead a n)
    (read : ReadOpcode permissions t (child old) (window 0) data bytes pos cap ⟨byte, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u)
    (atJump : AtCounted live m old 0 (window 0) (window 2) bp ra g data index bytes
      pos cap d count ordinal byte t u w) :
    readLE w.mem a n = readLE t.mem a n := by
  obtain ⟨frame, _, _, _, tok, _, counter⟩ := h.dup
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := atJump.handler
  change w.mem = nopOutputAt u.mem (child old) (window 0) (count + 1) at mem
  rw [mem, nopOutputAt_read _ (fun j hj => le_trans (by decide) (frame j hj)) counter]
  exact read.kept frame tok

/-- The HASH160 dispatch and its pushed link preserve the constructor
data from the same Step reached after DUP. -/
theorem FromConstructor.hash (oldFields : FromConstructor m i sig h t.mem)
    (run : Hash160Path permissions live m old 0 (window 0) (window 2) 0x7318
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h) 1 25 3 1 1 t v) :
    FromConstructor m i sig h v.mem := by
  apply oldFields.after
  intro a n read
  obtain ⟨_, _, path, _, jump, _, call⟩ := run
  rw [call.memory]
  exact ((read.dup.2.1.storeField 128 8 (by decide)).read_store _ _).trans
    (read.counted path jump)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
