import BtcLean.Impl.ISA.RV64.ExecuteParseResult

/-!
  # The two RV64 paths after the value parser

  Checked claims:
  * A non-nil error reaches the clearing path with both interface words.
  * A nil error selects script index one, applies separator zero
    and checks the shortened signature against the saved capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {pair len cap : Word}

/-- The checked return either keeps its error interface or carries
the active script range and signature lengths to record construction. -/
def Selection (sp vm len cap : Word) (r : Nat → Word) (ok : Bool) (u : State) : Prop :=
  u.regs 2 = sp ∧ u.regs 27 = r 27 ∧
    if ok then
      u.pc = btcdRV64ParseBaseSigVerifierBase + 220 ∧
      u.regs 5 = vm ∧ u.regs 6 = 0x9000 ∧ u.regs 7 = 25 ∧ u.regs 24 = 25 ∧
      u.regs 12 = len ∧ u.regs 25 = len + -1 ∧ u.regs 8 = cap ∧ u.regs 10 = r 10
    else u.pc = btcdRV64ParseBaseSigVerifierBase + 356 ∧
      u.regs 11 = btcdRV64ErrorStringITabBase ∧ u.regs 12 = btcdRV64ECDSAParseErrorBase

set_option maxHeartbeats 850000 in
-- The three range tests read the two headers and the saved arguments.
/-- With a nil error, the receiver's two-script array supplies
the selected second script and the bounds check accepts its zero
separator and the signature prefix. -/
theorem selectScript
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (top : r 2 = sp) (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (engine : readLE m (sp + 232) 8 = vm) (length : readLE m (sp + 216) 8 = len)
    (capacity : readLE m (sp + 224) 8 = cap) (fits : (len + -1).toNat ≤ cap.toNat)
    (fields : Span p.readable vm 440) (base : vm.toNat % 8 = 0)
    (slots : Span p.readable pair 48) (array : pair.toNat % 8 = 0)
    (ptr : readLE m (vm + 128) 8 = pair) (used : readLE m (vm + 136) 8 = 2)
    (current : readLE m (vm + 152) 8 = 1) (sep : readLE m (vm + 168) 8 = 0)
    (script : readLE m (pair + 24#64) 8 = 0x9000) (size : readLE m (pair + 32#64) 8 = 25)
    (room : readLE m (pair + 40#64) 8 = 25)
    (ok : Bool) (tag : r 11 = if ok then 0 else btcdRV64ErrorStringITabBase)
    (obj : r 12 = if ok then 0 else btcdRV64ECDSAParseErrorBase) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 134, r, m⟩
      (fun u => u.mem = m ∧ Selection sp vm len cap r ok u) := by
  rv_block mapped
  cases ok
  · rw [tag, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, top, rfl, rfl, tag, obj⟩
  rw [tag, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, engine, used, current, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot fields base (by decide) (by decide) (by decide),
    Spend.rvSlot fields base (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [ptr, BitVec.reduceMul, BitVec.reduceAdd, size, sep]
  rw [ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot fields base (by decide) (by decide) (by decide),
    Spend.rvSlot slots array (by decide) (by decide) (by decide),
    Spend.rvSlot fields base (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [top, BitVec.reduceAdd, room, script, length, capacity]
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, not_lt] using fits)]
  refine ⟨Spend.rvSlot slots array (by decide) (by decide) (by decide),
    Spend.rvSlot slots array (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
