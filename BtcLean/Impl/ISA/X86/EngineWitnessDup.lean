import BtcLean.Impl.ISA.X86.EngineWitnessDupMemory

/-!
  # A concrete x86-64 btcd caller for a push and OP_DUP

  Both scripts and the input index are arguments of the represented
  entry. The constructor and the two Step calls use the ordinary
  allocation and error conversion responder.

  Checked claims:
  * Every selected input within the reserved pointer array supplies
    the caller, stack and helper premises for OP_DUP.
  * The checked result agrees with scriptCheck when the selected
    witness is empty or the specification disables witness checking.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate outside window)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig : List UInt8} {first : Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- The helper stack has user permissions and avoids the protected
caller data, the allocated engine and the main stack. -/
theorem frame : DupFrame permissions live old (window 0) (window 2) 1003 :=
  ⟨readable (by decide), writable (by decide) (by decide),
    fun _ _ => outside (by decide) (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide), readable (by decide)⟩

/-- Every selected unlocking push supplies the concrete two-script
entry and all reached allocation and conversion responses. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (sigSmall : sig.length ≤ 10000) :
    DupEntry permissions live respond (memory i count sig) (Split.regs i [118])
      .unknown old 0 0x5000 (entry valid fit sigSmall) sig := by
  have ok := ordered valid fit sigSmall
  have link : readLE (memory i count sig) (Split.regs i [118] 4) 8 = 0x5000 :=
    Segment.readField (i := 7) ok rfl
  have guard : readLE (memory i count sig) (Split.regs i [118] 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  have parsed : Parses [118] := (parses_cons 118 []).mpr ⟨⟨118, []⟩, [], rfl, parses_nil⟩
  refine ⟨?_, helper ok, by rw [guard]; decide, ?_⟩
  · refine ⟨rfl, setup ok, rfl, rfl, rfl, rfl, by rw [link]; decide,
      objects, Split.clearAt, Push.free, parser ok,
      Split.parsed (data := 0xc000) (by decide) (by decide) (SplitFixture.unlocking ok)
        unlock.parses sigSmall,
      Split.parsed (data := 0x9000) (by decide) (by decide) (SplitFixture.locking ok)
        parsed (by decide), rfl, stackSetup ok, stackAllocations, transaction, ?_, ?_, ?_, ?_,
      by decide, Split.callsAt⟩
    · exact ⟨reload ok 16 rfl (text 24 rfl (by decide +kernel)),
        reload ok 17 rfl (text 25 rfl (by decide +kernel)),
        reload ok 15 rfl (text 23 rfl (by decide +kernel))⟩
    · exact ⟨reload ok 13 rfl (text 21 rfl (by decide +kernel)),
        reload ok 19 rfl (text 27 rfl (by decide +kernel)),
        reload ok 34 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩
    · exact ⟨reload ok 24 rfl (text 32 rfl (by decide +kernel)),
        reload ok 10 rfl (text 18 rfl (by decide +kernel)),
        reload ok 33 rfl (descriptor 40 rfl (by decide +kernel))⟩
    · exact ⟨reload ok 14 rfl (text 22 rfl (by decide +kernel)),
        reload ok 22 rfl (text 30 rfl (by decide +kernel)),
        reload ok 23 rfl (text 31 rfl (by decide +kernel))⟩
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact frame

/-- The zero-flag AMD64 caller returns the independent scriptCheck result
when witness checking is disabled or the selected witness is empty. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = [118])
    (unlock : PushSequence sig [first])
    (sigSmall : sig.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    SplitPushRun permissions live respond (memory i tx.body.inputs.val.length sig)
      (Split.regs i [118]) .unknown old 0 0xc000 (word sig.length) (word sig.length) 0x5000
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_dup flags ordered selected spent unlocking locking unlock sigSmall
    allowed (entry valid fit sigSmall) (machine valid fit unlock sigSmall)

end BtcLean.Impl.ISA.X86.EngineWitness.Dup
