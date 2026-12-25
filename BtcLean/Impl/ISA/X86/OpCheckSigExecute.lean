import BtcLean.Impl.ISA.Spend.PushOpcodes
import BtcLean.Impl.ISA.X86.OpCheckSigCloses

/-!
  # The runs of the x86-64 CHECKSIG opcode inside Execute

  Execute runs a key script correctly if the opcode returns the answer of the
  Script rule. This module proves this condition.

  Checked claims:
  * Every call of the opcode returns to the dispatcher with the answer of the
    Script rule, and the engine can go on.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized body count)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {old fs vm pair main alt ra script len sigCap thread data cap : Word} {m : Memory}
  {r : Nat → Word} {bytes pk : List UInt8} {d depth e fee shaFee checkFee askFee : Nat}
  {sig key : Script.Token} {prior : List Script.Token} {s : State} {flags : Script.Flags}
  {ctx : SpendContext}

/-- The bytes of a parsed script are a fixed slice. -/
theorem script_slice (h : ParseInput p live m old thread data cap bytes) :
    Slice (Fixed p live old) m data (word bytes.length) cap bytes where
  size := rfl
  room := ⟨h.fits, h.limit⟩
  span := ⟨h.backing.1, fun i hi =>
    ⟨((h.access.lookup i hi).2.2.1.2 i hi).2, h.backing.2 i hi, h.outside.1 i hi⟩⟩
  bytes := h.contents

/-- The runs of the opcode for a key script satisfy the condition of Execute. -/
theorem KeyCalls.runs
    (h : KeyCalls p live respond H fee shaFee checkFee askFee depth m old fs vm pair main ra script
      sigCap r bytes pk (pushWidth prior) prior.length flags ctx sig key s)
    (success : Success p live old fs vm pair m r script len sigCap main alt s)
    (clear : NewEngine.Clear old vm 440) (outside : DisjointRead main (24 * 1003) (child old) 440)
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (unlock : Spend.PushSequence bytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (many : prior.length + 2 ≤ 1000) (size : r 3 = word pk.length)
    (mask : (r 8).truncate 32 = Spend.btcdFlagWord flags) (nocache : r 9 = 0)
    (index : r 6 = word ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (spans : Spans (Fixed p live old) m (r 7)) (sized : Sized m (r 7))
    (tx : body m (r 7) = ctx.tx.body) (place : Place p H live old (r 14) depth m)
    (image : Image p (Lasting live old) m)
    (calls : Calls p (Responds respond) H e fee shaFee checkFee askFee (Lasting live old) m)
    (steady : Steady (Responds respond)) (deep : 2200 + e ≤ depth) :
    KeyRuns p live respond m old fs vm pair main ra script sigCap r bytes pk (pushWidth prior)
      prior.length flags (checkSigAnswer flags ctx .base pk sig.data key.data) sig key s := by
  obtain ⟨protect, regions, occupied, runtime, after⟩ := h
  refine ⟨protect, regions, occupied, runtime, fun u w v via path call => ?_⟩
  obtain ⟨ready, closes⟩ := after u w v via path call
  have kept := call.1.choose_spec.choose_spec.2.2.2.2.kept
  have keyFits : 0 + key.byteSize ≤ (r 1).toNat := by
    have := lock.size
    have := second.fits
    omega
  have sigFits : pushWidth prior + sig.byteSize ≤ sigCap.toNat := by
    have := unlock.lastSize
    have := first.fits
    rw [pushWidth]
    omega
  have ask : Question p live old r m
      (operands r vm script sigCap (pushWidth prior) sig key) flags pk sig.data key.data
      ctx.index := {
    mask := mask
    nocache := nocache
    indexAt := index
    valid := by
      rw [← Spend.TxRead.body_inputs, tx]
      exact valid
    spans := spans
    sized := sized
    scriptAt := by rw [size]; exact script_slice second
    parses := lock.1
    small := lock.length_le.trans_lt (by decide)
    keyAt := item_slice call.2.1 second kept (slice_room lock.kind keyFits second.limit)
    sigAt := item_slice call.2.2.1 first kept
      (slice_room (.inl (unlock.opcodes (token := sig) (by simp))) sigFits first.limit)
    short := ⟨lock.2.2.2, (unlock.bounds sig (by simp)).2⟩ }
  refine (engine_served call success clear outside place image calls steady deep ask tx ready
    many).mono fun t ⟨done, pushed, effect⟩ => ⟨done, fun bit answer => ?_⟩
  rw [answer] at done pushed
  exact closes t bit answer done pushed effect

end BtcLean.Impl.ISA.X86.OpCheckSig
