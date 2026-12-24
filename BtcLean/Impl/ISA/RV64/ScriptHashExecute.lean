import BtcLean.Impl.ISA.RV64.ScriptHashArrive
import BtcLean.Impl.ISA.RV64.ScriptHashKeyRun

/-!
  # Execute on a P2SH input with a one-key redeem script on RV64

  Checked claims:
  * From the entry of Execute, every run returns to the caller. The error is nil
    if and only if the redeem script has the right hash and the signature check
    of the rule answers true.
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
  {unlocking digest : List UInt8} {prior : List Script.Token} {sig redeem key : Script.Token}
  {flags : Script.Flags} {ctx : SpendContext} {t : State} {depth e k fee e' fee' budget : Nat}

/-- What Execute takes from the heap for a stack of `n` items. -/
def spendCost (H : GoHeap) (n hash check : Nat) : Nat :=
  redeemCost H n hash + (check + H.charge 24 + H.charge 24)

/-- Execute on a P2SH input. -/
theorem executeRun (services : Services p lib H S V E e fee e' fee' k)
    (h : Opened p H I S V E m old g vm pair main sdata scap data cap txs depth e e' k unlocking
      digest flags ctx)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, redeem]))
    (few : prior.length + 2 ≤ 999) (lock : Spend.KeyScript redeem.data key)
    (pushed : 1 ≤ key.opcode.toNat) (even : ra &&& ~~~1 = ra)
    (cost : ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) redeem.data sig.data heap +
          H.charge 1 ≤ budget)
    (room : spendCost H (prior.length + 2) fee budget ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔ Hash160.hash160 redeem.data = digest ∧
        Spend.checkSigAnswer flags ctx .base redeem.data sig.data key.data = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  have boundSig := seq.bounds sig (by simp)
  have total : (prior ++ [sig]).length = prior.length + 1 := by simp
  refine arriveRun (items := prior ++ [sig]) (rest := budget + H.charge 24 + H.charge 24) services h
    (by simpa using seq) (by omega) (by omega) lock.1 even (by omega)
    (by rw [total]; exact room) pc link top thread ptr mem
    (fun u bad pc sp g' no kept => next u pc sp g' (by simpa [bad] using no) kept)
    fun J heap now arr start scap q u right at_ => ?_
  have entered := at_.entered
  rw [total] at entered
  obtain ⟨sigPtr, sigCap, slot, read, sizes⟩ := at_.item prior.length (by omega)
  have get_ : (prior ++ [sig])[prior.length]'(by omega) = sig := by simp
  simp only [get_] at slot read sizes
  refine keyRun services.boxes services.covers services.calls h.room h.aligned h.apart entered
    (h.tools.after at_.frame at_.wide) at_.script lock pushed (by omega)
    (h.images.later at_.frame at_.wide) h.depths (h.inputs.later at_.frame.same at_.wide at_.field)
    (by rw [at_.field 0 4 (by decide)]; exact h.clean) slot read sizes
    (fun heap slices body => cost _ _ _ heap slices body) at_.room even
    fun u pc sp g' iff_ kept => next u pc sp g' (iff_.trans (by simp [right]))
      fun x input => (kept x (at_.wide x input)).trans (at_.frame.same x input)

end BtcLean.Impl.ISA.RV64.ScriptHash
