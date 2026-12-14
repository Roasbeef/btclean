import BtcLean.Impl.ISA.X86.EngineWitnessSequence
import BtcLean.Impl.ISA.X86.ExecutePushOverLimit

/-!
  # The indexed AMD64 fixture reaches the first excess stack depth

  The extra item fits the linked allocation. The depth check runs
  after its insertion, so Execute calls the conversion helper with
  error 16 and returns without PopBool. The concrete caller keeps
  WITNESS off. The pure error precedes every witness check.

  Checked claims:
  * The same fixture supplies the reached stack-error response.
  * All 1,001 pushes execute and the public error agrees with
    scriptCheck on the selected input for every choice of pure flags.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- The constructor returns an engine whose live links and fields are
protected by the original responder at the depth-error conversion. -/
theorem limitMachine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    PushOverLimitEntry permissions live respond (memory i count bytes) (regs i bytes)
      .unknown old 0 0x5000 (entry valid fit small) bytes := by
  obtain ⟨witness, env, clean, pushOnly, minimal, stack, low, up, canonical, runtime, apart,
    free, image, first, second, length, support, allocations, src, images, code, drop, _,
    link, calls⟩ := machine valid fit seq small (by omega)
  refine ⟨witness, env, clean, pushOnly, minimal, stack, low, up, canonical, runtime, apart,
    free, image, first, second, length, support, allocations, src, images, code,
    ⟨drop.convert, drop.table⟩, link, ?_⟩
  intro vm pair main alt s ret
  obtain ⟨clear, during, saved, reply, _⟩ := calls vm pair main alt s ret
  exact ⟨clear, during, ⟨fun _ _ h _ => h.mono saved.original, saved.stack, saved.engine⟩,
    reply⟩

/-- On the selected input, the linked stack-size rejection gives
scriptCheck's verdict for all 1,001-item push sequences within the
script byte limit. -/
theorem agreesLimit (flags : Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    PushOverLimitRun permissions live respond (memory i tx.body.inputs.val.length bytes)
      (regs i bytes) .unknown old 0 0 0 0x5000 bytes tokens
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_pushSequenceOverLimit flags ordered selected spent sig pk seq small depth
    (entry valid fit small) (limitMachine valid fit seq small depth)

end BtcLean.Impl.ISA.X86.EngineWitness.Sequence
