import BtcLean.Impl.ISA.X86.ModelRegions
import BtcLean.Impl.ISA.X86.OpCheckSigCloses

/-!
  # The runtime calls of the example around the opcode

  Checked claims:
  * One signature check takes little from the arena, for every transaction in
    range.
  * When the opcode has returned, the runtime can answer the calls of the final
    stack check, and it keeps the item that the opcode has pushed.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script (SpendContext pushEncoding_length_le)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Returned Pushed area late opcodeCost operands)
open BtcLean.Impl.ISA.X86.SigParse (Args)

variable {k d depth n cost : Nat} {x fs ra bp g : Word} {m start heap : Memory} {tx : TxBody}
  {q : Args} {cur : RV64.SigParse.Cursor} {script sig : List UInt8} {s t v : State}
  {flags : Script.Flags} {bit : Bool}

private theorem charge_le (n : Nat) : arena.heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- One signature check takes less than 32 MiB. -/
theorem cost_small (same : body m (q.vm + 8) = tx) (limits : Spend.TxLimits tx)
    (small : script.length ≤ 10000) (short : sig.length ≤ 520) :
    opcodeCost arena.heap 0 32 0 0 q cur script sig m ≤ 2 ^ 25 := by
  have ins := congrArg (fun b : TxBody => b.inputs.val.length) same
  have outs := congrArg (fun b : TxBody => b.outputs.val.length) same
  simp only [Spend.TxRead.body_inputs, Spend.TxRead.body_outputs] at ins outs
  have few := limits.inputs
  have some' := limits.outputs
  have push := pushEncoding_length_le short
  have deleted := BaseVerify.deleted_length (script.drop cur.sep) sig
  have dropped : (script.drop cur.sep).length ≤ script.length := by
    rw [List.length_drop]
    omega
  simp only [opcodeCost, OpCheckSig.checkCost, SigParse.parseCost, BaseVerify.charge,
    Removal.charge, Legacy.charge, Clone.charge, SigParse.Verifier.made, DoubleHash.cost, ins, outs]
  have c := charge_le
  have c1 := c 24
  have c2 := c 1
  have c3 := c (Script.pushEncoding sig).length
  have c4 := c (script.drop cur.sep).length
  have c5 := c (Script.findAndDelete (script.drop cur.sep)
    (Script.pushEncoding sig)).length
  have c6 := c (8 * tx.inputs.val.length)
  have c7 := c (8 * tx.outputs.val.length)
  have c8 := c (96 * tx.inputs.val.length)
  have c9 := c (32 * tx.outputs.val.length)
  have c10 := c 32
  have c11 := c 120
  have c12 := c 8
  have c13 := c 4
  omega

/-- An effect never gives words back, and it takes at most its cost. -/
theorem effect_used {sp : Word} {rs : List (Word × Nat)}
    (e : GoEffect permissions writerAssert arena.heap sp rs cost m heap) :
    arena.used m ≤ arena.used heap ∧ arena.used heap ≤ arena.used m + cost := by
  have one : arena.used m ≤ 0xf1fff800000 := min_le_left _ _
  have two : arena.used heap ≤ 0xf1fff800000 := min_le_left _ _
  have room := e.grown.room
  change 8 * (0xf1fff800000 - arena.used m) ≤ 8 * (0xf1fff800000 - arena.used heap) + cost at room
  refine ⟨?_, by omega⟩
  by_contra less
  have pos : (spot (arena.used heap)).toNat = _ := spot_nat two
  have live := e.grown.live (spot (arena.used heap)) (.inl (by
    change _ < 0x4000000 + 8 * arena.used m
    omega))
  change _ < 0x4000000 + 8 * arena.used heap ∨
    0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ _ at live
  omega

/-- The runtime keeps the item that the opcode has pushed. -/
theorem item_held (pushed : Pushed permissions arena.heap bit
      (StackPush.slot (spot 61) d) m heap) :
    Span (Busy (arena.used heap)) (readLE heap (StackPush.slot (spot 61) d + 0) 8)
      (readLE heap (StackPush.slot (spot 61) d + 8) 8).toNat := by
  cases bit with
  | false =>
    obtain ⟨ptr, len, -⟩ := pushed
    rw [ptr, len]
    exact ⟨by decide, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | true =>
    obtain ⟨o, ⟨ptr, len, -⟩, new, -⟩ := pushed
    rw [ptr, len]
    refine ⟨by have := new.read.1; exact this, fun j hj => ⟨new.live j hj, fun mine => ?_⟩⟩
    exact new.free j hj (arena.heap.self m _ mine)

/-- When the opcode has returned, the runtime can answer the calls of the final
stack check. -/
theorem closes (small : d < 1003) (many : 6070 ≤ arena.used v.mem)
    (few : arena.used v.mem + cost + 86 ≤ 0xf1fff800000)
    (pushed : Returned permissions arena.heap (spot 0) (spot 61) d flags sig (.ok bit) v t)
    (effect : GoEffect permissions writerAssert arena.heap (child old - 72)
      (late old (spot 0) (spot 61) d) cost v.mem t.mem) :
    Closes permissions live respond start old fs (spot 0) (spot 61) bp ra g d t := by
  obtain ⟨-, -, -, pushed⟩ := pushed
  obtain ⟨low, high⟩ := effect_used effect
  refine ⟨Busy (arena.used t.mem), drop_live (by omega) (by omega) small, item_held pushed,
    box_runtime (by omega), fun u via _ => ?_⟩
  obtain ⟨more, less, -⟩ := converted via (by omega)
  refine ⟨Busy (arena.used u.mem), ⟨fun b n alive _ => alive.mono fun x h => ?_,
    busy_stack (by decide) (by decide), busy_arena (by decide) (by
      rw [spot_nat (by decide)]
      omega) (by omega)⟩, box_runtime (by omega)⟩
  obtain ⟨place, free⟩ := busy_live h
  exact ⟨by omega, free⟩

end BtcLean.Impl.ISA.X86.Model
