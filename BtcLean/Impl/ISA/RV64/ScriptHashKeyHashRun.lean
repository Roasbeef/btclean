import BtcLean.Impl.ISA.RV64.ScriptHashKeyHashReach
import BtcLean.Impl.ISA.RV64.ScriptHashSign
import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # The key-hash redeem script on RV64

  Checked claims:
  * From the first opcode of `OP_DUP OP_HASH160 <hash> OP_EQUALVERIFY
    OP_CHECKSIG` as redeem script, every run returns to the caller of Execute.
    The error is nil if and only if the key hashes to the commitment and the
    signature check of the rule answers true.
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
  {I : Word → Prop} {m heap : Memory}
  {old g vm arr main ra data cap q txs sigPtr keyPtr : Word}
  {bytes sig key inner : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {t : State} {depth d e k fee e' fee' budget sigCap keyCap : Nat}

/-- The redeem script with the signature and the key as the top items of the
saved stack. -/
theorem keyHashRun (services : Services p lib H S V E e fee e' fee' k) (concats : Concats p lib H)
    (deep : 1232 + e' ≤ depth ∧ 288 + e ≤ depth ∧ 344 + k ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (at_ : Entered p H I m heap old g vm arr main ra data cap q bytes depth (d + 2) t)
    (tools : Tools p I m) (handlers : Handlers p I m) (verify : VerifyCode p I m)
    (dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN))
    (redeem : ParseInput p I m old g data cap bytes)
    (lock : bytes = Script.payToPubKeyHashScript inner) (size : inner.length = 20)
    (bound : d + 4 ≤ 1000)
    (images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p V I old vm txs flags ctx m m)
    (clean : readLE m (vm + word 0) 4 &&& 32 = 0)
    (sigItem : NewEngine.SliceAt m (q + word (24 * d)) sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (q + word (24 * (d + 1))) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63)
    (cost : ∀ heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) bytes sig heap + H.charge 1 ≤ budget)
    (room : H.charge 20 + fee + (H.charge 1 + H.charge 21 + H.charge 24) +
      (budget + H.charge 24 + H.charge 24) ≤ H.room heap) (even : ra &&& ~~~1 = ra)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔ Spend.keyHashAnswer flags ctx .base inner sig key = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  refine (keyHashReach (rest := budget + H.charge 24 + H.charge 24) services concats
    ⟨by omega, deep.2⟩ aligned apart at_ handlers verify dup redeem lock size bound sigItem keyItem
    keyRead caps.2 sizes.2 room even).bind fun u done => ?_
  have form := lock.trans (Spend.keyHashEncoding size)
  have total : bytes.length = 25 := by simp [form, size]
  rcases done with ⟨right, J, heap', ordinal, count, now⟩ | ⟨wrong, pc, sp, g', tag, kept⟩
  · have text (b : Word) (v : List UInt8) (read : Span I b v.length ∧ Span p.readable b v.length ∧
        ∀ i (hi : i < v.length), m (b + word i) = v[i].toBitVec) :
        Span J b v.length ∧ Span p.readable b v.length ∧
          ∀ i (hi : i < v.length), heap' (b + word i) = v[i].toBitVec :=
      ⟨read.1.mono now.wide, read.2.1, fun i hi =>
        (now.frame.same _ (read.1.2 i hi)).trans (read.2.2 i hi)⟩
    refine signRun (slices := ⟨keyPtr, keyCap, sigPtr, sigCap⟩) (flags := flags) (ctx := ctx)
      (sig := sig) (key := key) (budget := budget) services.boxes services.covers services.calls
      now.world deep.1 aligned apart (tools.after now.frame now.wide) now.script now.ready
      (by omega) now.limit (by omega) (by omega) (by simp [form, size])
      (images.later now.frame now.wide) depths
      (inputs.later now.frame.same now.wide now.field)
      (by rw [now.field 0 4 (by decide)]; exact clean) now.scripts now.list now.keyItem now.sigItem
      (text _ _ keyRead) (text _ _ sigRead) sizes caps (fun h body => cost h _ body) now.room even
      fun v pc sp g' iff_ kept => ?_
    refine next v pc sp g' ?_ fun x mem => (kept x (now.wide x mem)).trans (now.frame.same x mem)
    rw [iff_, Spend.keyHashAnswer, ite_eq_left right, lock]
  refine next u pc sp g' ?_ kept
  rw [Spend.keyHashAnswer, ite_eq_right wrong]
  exact iff_of_false (by simpa using tag) nofun

end BtcLean.Impl.ISA.RV64.ScriptHash
