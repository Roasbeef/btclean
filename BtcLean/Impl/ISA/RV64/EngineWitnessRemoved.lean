import BtcLean.Impl.ISA.RV64.EngineWitnessFindReturned

/-!
  # The caller's RV64 legacy scriptCode result

  Checked claims:
  * The disjoint original length slot survives the scanner.
  * Returning through removeSignature yields the independent script
    code in the measured slice and sets the exact deletion flag.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The saved length of the original script lies above all scanner
writes, including the caller-side argument stores and private scratch. -/
theorem FindAllocation.original (grant : FindAllocation scratch g u) (ask : FindRequest f g)
    (find : PatternFind h bytes z f) (result : PatternOutput j bytes y z) :
    readLE u.mem (patternEntrySP + 72) 8 = 25 := by
  rw [grant.caller.2.2.2.read (bufferCaller (by decide) (by decide) (by decide)),
    ask.frame _ _ (separate (by decide) (by decide) (by decide)), find.mem]
  exact result.program.2.1

/-- The base verifier receives the selected script and the exact
length-change bit through the two original returns. -/
structure Removed (h bytes : List UInt8) (s u : State) : Prop where
  /-- Both linked returns follow the same scan and the saved length. -/
  trace : ∃ t, FindReturned h bytes s t ∧
    readLE t.mem (patternEntrySP + 72) 8 = 25 ∧ Returns permissions t (· = u)
  /-- Writes are confined to the scanner and its output array. -/
  frame : FindFrame s.mem u.mem
  /-- The two original operands and method images remain readable. -/
  view : FindView h bytes u.mem
  /-- The base method resumes at the actual link of the removal call. -/
  pc : u.pc = btcdRV64BaseSigVerifierVerifyBase + 54
  /-- The base method has recovered its active stack and goroutine. -/
  caller : u.regs 2 = removalSP ∧ u.regs 27 = 0x6000
  /-- Only the matching case uses newly allocated bytes. -/
  pointer : u.regs 10 = if bytes = h then deletionPtr else 0x9000
  /-- The exact length and capacity reach the caller. -/
  size : u.regs 11 = word (keyHashCode h bytes).length ∧ u.regs 12 = 25
  /-- The returned slice reads back as the independently computed script. -/
  program : ShaReply.argument u.mem (u.regs 10) (u.regs 11) = keyHashCode h bytes
  /-- The change flag records deletion of the full signature push. -/
  changed : u.regs 13 = if bytes = h then 1 else 0

/-- The reached inner result and the original saved length imply
the actual base method continuation with exact bytes and flag. -/
theorem FindReturned.back (result : FindReturned h bytes s t)
    (length : readLE s.mem (patternEntrySP + 72) 8 = 25) : ∃ u, Removed h bytes s u := by
  have oldLen : readLE t.mem (patternEntrySP + 72) 8 = 25 :=
    (result.frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans length
  have size : (keyHashCode h bytes).length = if bytes = h then 4 else 25 := by
    rw [keyHashCode]
    split
    · rfl
    exact keyHashLength result.view.size
  have len := result.size.1
  rw [size] at len
  have width : t.regs 11 = if decide (bytes = h) then 4 else 25 := by
    simp only [len, decide_eq_true_eq]
    split <;> rfl
  have code := result.view.code 5 rfl
  obtain ⟨last, u, path, decoded, ret, pc, mem, top, g, dst, n, cap, bit⟩ :=
    removalReturn (changed := decide (bytes = h)) code.1 code.2.1
      (readable (by decide)) (by decide) result.caller.1 result.view.slots.2.1 oldLen width
  rw [← result.pc] at path
  refine ⟨u, ⟨t, result, oldLen, last, u, path, decoded, ret, rfl⟩,
    mem.symm ▸ result.frame, mem.symm ▸ result.view, pc,
    ⟨top.trans (by decide), g.trans result.caller.2⟩, dst.trans result.pointer,
    ⟨n.trans result.size.1, cap.trans result.size.2⟩, ?_, ?_⟩
  · rw [mem, dst, n]
    exact ShaReply.reads result.size.1 (by rw [size]; split <;> decide) result.stored
  simpa only [decide_eq_true_eq] using bit

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
