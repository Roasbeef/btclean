import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralSource
import BtcLean.Impl.ISA.X86.VerifyUnlockCapacity

/-!
  # The locking interpreter under a different scriptSig

  The spent script occupies one 4 KiB page. The locking call never
  refers to this page, so the same call can be placed in the memory
  of any other scriptSig. This gives the retained locking source for
  scripts whose pushes may be empty.

  Checked claims:
  * Replacing the scriptSig page keeps the entire locking call.
  * External reads of any scriptSig have a P2PKH locking source.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (install)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig other pk hash : List UInt8} {m out : Memory} {a array : Word} {n count : Nat}
  {items : Core.StackItems.Items} {s : State}

private theorem readBytes {m heap : Memory} :
    ∀ {n : Nat}, (∀ i, i < n → heap (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) →
      readLE heap a n = readLE m a n
  | 0, _ => rfl
  | n + 1, same => by
    rw [readLE, readLE, readBytes fun i hi => same i (by omega), same n (by omega)]

private theorem singleByte {m heap : Memory} (eq : readLE heap a 1 = readLE m a 1) :
    heap a = m a := by
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

private theorem installedByte (base : Memory) (same : out a = install base other a) :
    install out sig a = install base sig a := by
  unfold install at same ⊢
  split_ifs at same ⊢ with page
  · rfl
  exact same

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem protectedRead
    (keep : ∀ a k, Protected live low sp (registers 9) a k →
      readLE out a k = readLE (Split.memory other pk) a k)
    (safe : Protected live low sp (registers 9) a n) :
    readLE (install out sig) a n = readLE (Split.memory sig pk) a n :=
  readBytes fun i hi => installedByte _ (singleByte (keep _ _ (safe.field i 1 (by omega))))

private theorem installedImage {code : Array (BitVec 8)}
    (frame : LockFrame permissions live low sp (registers 9) (Split.memory other pk) out)
    (mapped : Mapped a code (Split.memory sig pk))
    (exec : UserSpan permissions.executable a code.size) (liveAt : Span live a code.size) :
    Mapped a code (install out sig) := by
  have outside (i : Nat) (hi : i < code.size) :
      ¬ (a + BitVec.ofNat 64 i - 0x2000).toNat < 4096 := by
    obtain ⟨_, lower, upper⟩ : 2 ^ 47 > (a + BitVec.ofNat 64 i).toNat ∧
        0x50000 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0xc00000 :=
      exec.2 i hi
    have page : (0x2000 : Word).toNat = 0x2000 := rfl
    rw [BitVec.toNat_sub]
    omega
  have prior : Mapped a code (Split.memory other pk) := by
    intro i hi
    rw [← mapped i hi]
    simp only [Split.memory, install, outside i hi, ite_false]
  have now := frame.2 prior exec liveAt
  intro i hi
  rw [← now i hi]
  simp only [install, outside i hi, ite_false]

/-- The locking call depends on scriptSig only through one page, which
neither the stack nor either interpreter frame shares. -/
theorem lockWithScript (small : pk.length ≤ 10000)
    (lock : LockStack permissions live 0 sp low 0x6000 0xc0ffee data (data + word pk.length)
      registers (Split.memory other pk) pk array count items s) :
    LockStack permissions live 0 sp low 0x6000 0xc0ffee data (data + word pk.length)
      registers (Split.memory sig pk) pk array count items
      { s with mem := install s.mem sig } := by
  have same := Core.SplitScript.frame s.mem sig
  have frame : LockFrame permissions live low sp (registers 9) (Split.memory sig pk)
      (install s.mem sig) :=
    ⟨fun _ _ safe => protectedRead lock.frame.1 safe,
      fun mapped exec liveAt => installedImage lock.frame mapped exec liveAt⟩
  have page : Span live 0x2000 4096 := held (by decide)
  have call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 registers 523 (registers 6)
      2304 { s with mem := install s.mem sig } := by
    have h := lock.call
    unfold EvalCall at h ⊢
    dsimp only
    exact h
  have saved : Unlocked live (0 + coreAMD64VerifyScriptBase) sp low 0x6000 0xc0ffee registers
      (Split.memory sig pk) { s with mem := install s.mem sig } := by
    obtain ⟨tls, err, regs, args, wit, stack, _⟩ := lock.saved
    refine ⟨tls, err, ?_, ?_, ?_, ?_, frame.1⟩
    · unfold Saved at regs ⊢
      dsimp only
      exact regs
    · unfold Inputs at args ⊢
      dsimp only
      exact args
    · exact (same _ _ (separate (by decide) (by decide) (by decide))).trans wit
    exact (same _ _ (separate (by decide) (by decide) (by decide))).trans stack
  have old := Split.context (sig := sig) small
  have res := (Split.caller (sig := sig) small).1
  have ctx := LockFrame.context (r := registers) (u := { s with mem := install s.mem sig })
    frame old res Split.guards
  have loc : data.toNat = 0x10000 := rfl
  have bytes : Span live data pk.length := held (by omega)
  have gap : DisjointRead low 136 data pk.length :=
    separate (by decide) (by omega) (.inr (by change 0x10000 + _ ≤ 0x27538; omega))
  have reader : Span live (0 + coreAMD64EvalScriptBase + 0xd3b0) coreAMD64GetOp.size :=
    held (by decide +kernel)
  have object : Span live (registers 6) 32 := held (by decide)
  have apart : DisjointRead low 136 (registers 6) 32 :=
    separate (by decide) (by decide) (by decide)
  have script := Split.locking (sig := sig) small
  let next : State := { s with mem := install s.mem sig }
  have image := LockFrame.locking (r := registers) (bias := 0) (u := next)
    frame script object apart bytes gap reader
  refine ⟨call, saved, ?_, ?_, ?_, frame,
    image.forCall (s := next) ctx .refl (fun _ _ _ => rfl) call
      (.inr rfl) (ctx.exec.2 523 (by decide +kernel)).1,
    LockFrame.inputs (r := registers) (bias := 0) (u := next) frame call old res script
      bytes gap (readable (by omega)) reader⟩
  · exact (congrArg (BitVec.truncate 32)
      (same _ _ (separate (by decide) (by decide) (by decide)))).trans lock.bit
  · have empty := lock.backup
    unfold Core.Output.Header at empty ⊢
    dsimp only
    exact empty
  apply lock.main.after
  · have head := lock.main.header
    unfold Core.Output.Header at head ⊢
    dsimp only
    exact head
  exact fun a k away => same a k (away _ _ page)

omit supplied in
private theorem pushOnes : Spend.PushSequence [1, 1, 1, 1] [⟨1, [1]⟩, ⟨1, [1]⟩] := by
  apply Spend.PushSequence.cons (rest := [1, 1]) (by decide) (by decide) (by decide)
  exact Spend.PushSequence.cons (rest := []) (by decide) (by decide) (by decide) .nil

/-- External reads of the initial memory identify a complete locking
interpreter whatever scriptSig the input supplies. -/
theorem scriptSource {input : TxIn} {coin : Coin}
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (keep : ∀ a n, External a n → readLE m a n =
      readLE (Split.memory input.scriptSig.code.val coin.output.scriptPubKey.code.val) a n) :
    Source hash m := by
  let first : TxIn := { input with scriptSig := ⟨⟨[1, 1, 1, 1], by decide⟩⟩ }
  obtain ⟨old, count, p, q, y, path, _⟩ :=
    KeyHash.reach (input := first) (coin := coin) pushOnes pk size
  have depth := path.capacity rfl
  subst count
  obtain ⟨_, ref, _, _, lock, _⟩ := path
  have length := Spend.keyHashLength size
  rw [pk] at keep
  rw [Spend.keyHashEncoding size] at length keep lock
  have next := lockWithScript (sig := input.scriptSig.code.val) (length.le.trans (by decide))
    (by rw [length]; exact lock)
  rw [length] at next
  refine ⟨input.scriptSig.code.val, [1], [1], p, q, old, _, ?_,
    fun a n gap => (keep a n gap.outer).trans (next.frame.1 a n gap.1).symm⟩
  rw [Spend.keyHashEncoding size]
  exact next

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
