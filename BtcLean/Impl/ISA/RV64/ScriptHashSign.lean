import BtcLean.Impl.ISA.RV64.ScriptHashSignature
import BtcLean.Impl.ISA.RV64.ScriptHashSpendRun

/-!
  # The final OP_CHECKSIG of a redeem script on RV64

  Checked claims:
  * Every run from OP_CHECKSIG at the end of the redeem script returns to the
    caller of Execute.
  * Execute returns nil exactly when the independent signature check says yes.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {old g vm arr main ra data cap txs : Word}
  {bytes sig key : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {slices : SigParse.Args} {step : State} {depth pos d e fee budget ordinal count : Nat}

/-- OP_CHECKSIG with the signature and the key on the stack, and the end of the
redeem script. -/
theorem signRun (boxes : Boxes p lib H) (covers : Digest.Covers p H S e fee)
    (calls : OpCheckSig.Calls p lib H S V E e fee)
    (w : World p H I m old g vm arr main depth) (deep : 1232 + e ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (tools : Tools p I m)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data 2 bytes pos
      cap.toNat (d + 2) ordinal count step)
    (bound : d + 2 ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (last : pos + 1 = bytes.length) (byte : bytes[pos]'(by omega) = 172)
    (images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p V I old vm txs flags ctx m step.mem)
    (clean : readLE step.mem (vm + word 0) 4 &&& 32 = 0)
    (scripts : readLE step.mem (vm + word 128) 8 = arr ∧ readLE step.mem (vm + word 136) 8 = 3 ∧
      readLE step.mem (vm + word 168) 8 = 0)
    (list : Span I arr 96 ∧ Span p.readable arr 96 ∧ arr.toNat % 8 = 0 ∧
      NewEngine.SliceAt m (arr + 48) data (word bytes.length) cap)
    (keyItem : NewEngine.SliceAt step.mem (StackPush.slot main (d + 1)) slices.key (word key.length)
      (word slices.keyCap))
    (sigItem : NewEngine.SliceAt step.mem (StackPush.slot main d) slices.sig (word sig.length)
      (word slices.sigCap))
    (keyRead : Span I slices.key key.length ∧ Span p.readable slices.key key.length ∧
      ∀ i (hi : i < key.length), m (slices.key + word i) = key[i].toBitVec)
    (sigRead : Span I slices.sig sig.length ∧ Span p.readable slices.sig sig.length ∧
      ∀ i (hi : i < sig.length), m (slices.sig + word i) = sig[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ slices.sigCap ∧ slices.sigCap < 2 ^ 63) ∧
      key.length ≤ slices.keyCap ∧ slices.keyCap < 2 ^ 63)
    (cost : ∀ heap, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) bytes sig heap + H.charge 1 ≤ budget)
    (room : budget + H.charge 24 + H.charge 24 ≤ H.room m) (even : ra &&& ~~~1 = ra)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔ Spend.checkSigAnswer flags ctx .base bytes sig key = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post step := by
  refine signatureStep (slices := slices) (flags := flags) (ctx := ctx) (sig := sig) (key := key)
    (budget := budget) covers calls w deep aligned apart script ready bound limit small (by omega)
    byte images depths inputs ⟨scripts.1, scripts.2.1, ready.fields.1, scripts.2.2⟩ list keyItem
    sigItem keyRead sigRead sizes caps cost (by omega) even
    (fun u ptr bit answer done own top => ?_) fun u failure err answer _ pc sp g' no kept => ?_
  · have script1 := script.rebase done.frame.same fun _ => id
    have after := done.after
    rw [last] at after
    have left := done.grown.room
    refine closeRun boxes done.world (tools.after done.frame fun _ => id) script1 small (by omega)
      apart after ((done.engine 136 8 (by decide) (by decide) (by decide) (by decide)).trans
        scripts.2.1) even
      (.inl ((done.engine 392 8 (by decide) (by decide) (by decide) (by decide)).trans
        inputs.route.1))
      (by
        rw [done.engine 0 4 (by decide) (by decide) (by decide) (by decide)]
        exact clean) own top (by omega)
      fun v pc sp g' eq' kept => next v pc sp g' ?_ fun x mem =>
        (kept x mem).trans (done.frame.same x mem)
    rw [eq', answer]
    cases bit <;> simp
  · refine next u pc sp g' ?_ kept
    rw [answer]
    simpa using no

end BtcLean.Impl.ISA.RV64.ScriptHash
