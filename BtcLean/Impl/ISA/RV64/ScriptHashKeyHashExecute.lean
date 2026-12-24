import BtcLean.Impl.ISA.RV64.ScriptHashArrive
import BtcLean.Impl.ISA.RV64.ScriptHashKeyHashRun

/-!
  # Execute on a P2SH input with a key-hash redeem script on RV64

  Checked claims:
  * From the entry of Execute, every run returns to the caller. The error is nil
    if and only if the redeem script has the right hash and the key-hash answer
    of the rule is true.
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
  {I : Word → Prop} {m : Memory} {old g vm pair main ra sdata scap data cap txs : Word}
  {unlocking digest inner : List UInt8} {prior : List Script.Token}
  {sig key redeem : Script.Token} {flags : Script.Flags} {ctx : SpendContext} {t : State}
  {depth e k fee e' fee' budget : Nat}

/-- What the redeem script takes from the heap at most. The three terms of the
second group belong to the Boolean and the error of OP_EQUALVERIFY. -/
def keyHashCost (H : GoHeap) (hash check : Nat) : Nat :=
  H.charge 20 + hash + (H.charge 1 + H.charge 21 + H.charge 24) +
    (check + H.charge 24 + H.charge 24)

/-- Execute on a P2SH input around P2PKH. -/
theorem executeKeyHashRun (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H)
    (h : Opened p H I S V E m old g vm pair main sdata scap data cap txs depth e e' k unlocking
      digest flags ctx)
    (verify : VerifyCode p I m) (dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN))
    (deep : 344 + k ≤ depth)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, key, redeem]))
    (few : prior.length + 3 ≤ 998)
    (lock : redeem.data = Script.payToPubKeyHashScript inner) (width : inner.length = 20)
    (even : ra &&& ~~~1 = ra)
    (cost : ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) redeem.data sig.data heap +
          H.charge 1 ≤ budget)
    (room : redeemCost H (prior.length + 3) fee + keyHashCost H fee budget ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔ Hash160.hash160 redeem.data = digest ∧
        Spend.keyHashAnswer flags ctx .base inner sig.data key.data = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  have total : (prior ++ [sig, key]).length = prior.length + 2 := by simp
  refine arriveRun (items := prior ++ [sig, key]) (rest := keyHashCost H fee budget) services h
    (by simpa using seq) (by omega) (by omega) (lock ▸ Spend.keyHashParses width) even
    (by unfold keyHashCost; omega)
    (by rw [total]; exact room) pc link top thread ptr mem
    (fun u bad pc sp g' no kept => next u pc sp g' (by simpa [bad] using no) kept)
    fun J heap now arr start scap q u right at_ => ?_
  have entered := at_.entered
  rw [total] at entered
  obtain ⟨sigPtr, sigCap, sigSlot, sigRead, sigSize⟩ := at_.item prior.length (by omega)
  obtain ⟨keyPtr, keyCap, keySlot, keyRead, keySize⟩ := at_.item (prior.length + 1) (by omega)
  have getSig : (prior ++ [sig, key])[prior.length]'(by omega) = sig := by simp
  have getKey : (prior ++ [sig, key])[prior.length + 1]'(by omega) = key := by simp
  simp only [getSig] at sigSlot sigRead sigSize
  simp only [getKey] at keySlot keyRead keySize
  refine keyHashRun services concats ⟨h.room, h.deep.2.1, deep⟩ h.aligned h.apart entered
    (h.tools.after at_.frame at_.wide) (h.handlers.after at_.frame at_.wide)
    (verify.after at_.frame at_.wide) ⟨dup.1, dup.2.1.mono at_.wide, dup.now at_.frame⟩ at_.script
    lock width (by omega) (h.images.later at_.frame at_.wide) h.depths
    (h.inputs.later at_.frame.same at_.wide at_.field)
    (by rw [at_.field 0 4 (by decide)]; exact h.clean) sigSlot keySlot sigRead keyRead
    ⟨sigSize.1, keySize.1⟩ ⟨sigSize.2, keySize.2⟩
    (fun heap slices body => cost _ _ _ heap slices body) at_.room even
    fun u pc sp g' iff_ kept => next u pc sp g' (iff_.trans (by simp [right]))
      fun x input => (kept x (at_.wide x input)).trans (at_.frame.same x input)

end BtcLean.Impl.ISA.RV64.ScriptHash
