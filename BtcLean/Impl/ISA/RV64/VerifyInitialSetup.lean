import BtcLean.Impl.ISA.RV64.VerifySequenceSetup

/-!
  # Initializing the RV64 token reader for mixed push lengths

  Checked claims:
  * The interpreter setup needs library bindings only for actual tokens.
    No payload allocation is assumed.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop} {sp guard canary : Word}
  {s : State}
variable {m : Memory} {remaining : Word → Prop} {low : Word}
variable {bias fn move data stop : Word} {op : UInt8} {tail : List UInt8}
  {tokens : List Script.Token}

/-- A complete list of decoded tokens with resolved copy imports
supplies the reader and growth resources at the interpreter call. -/
theorem setupReadsAt {ret arg record : Word}
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (minimal : r 13 &&& 64 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      arg data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 arg 32)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live arg 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (tables : PairTables p live m bias sp (r 15))
    (library : ∀ token ∈ tokens, PairLibrary p live bias move sp (r 15) m token.data.length)
    (parsed : Script.Token.readAll (op :: tail) = tokens)
    (small : (op :: tail).length ≤ 10000)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r ret arg record s)
    (even : ret &&& ~~~1 = ret) (fields : Fields sp (r 15) s.regs)
    (intact : Intact r sp canary m s.mem) :
    Eval.Payload.Sequence.Setup p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail) := by
  have prog := locking.programAt loaded frames env call even fields intact.1
  have inputs := copy.inputsAt env call.2.2.1 fields intact
  have reader := copy.reader (s := s) text script intact.1
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have table : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size := by
    rw [(Eval.copyTarget bias).1]
    rw [← (StackCopy.addresses bias).2.1] at maximum
    exact maximum
  have dst := call.2.2.1
  have input := call.2.2.2.1
  refine ⟨prog, reader, inputs, table, tables.afterAt copy dst fields intact.1,
    readable, small, policy,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [input]
    exact object
  · rw [input, Eval.Numeric.readerBase space]
    exact reach.storeField 32 112 (by decide)
  · rw [dst, input]
    exact locking.object.1.storeField 56 24 (by decide)
  · rw [dst]
    exact locking.script.1.storeField 56 24 (by decide)
  · rw [parsed]
    exact fun token mem => (library token mem).afterAt dst fields intact.1

end BtcLean.Impl.ISA.RV64.Verify
