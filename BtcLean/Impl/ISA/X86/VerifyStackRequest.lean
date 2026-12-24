import BtcLean.Impl.ISA.X86.CheckSigChecker
import BtcLean.Impl.ISA.X86.VerifyStackHelper
import BtcLean.Impl.ISA.X86.VerifyStackLinked

/-!
  # The x86-64 interpreter's call meets EvalChecksig's conditions

  The proof of EvalChecksig states what its caller must provide. This module
  shows that the interpreter provides it for every P2PK input.

  Checked claims:
  * Both operands and the whole locking script are readable and lie outside
    the helper's stack.
  * The checker's method table names the linked CheckECDSASignature.
  * The helper has 64 KiB of stack for itself and its callees.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open Core.SequencePool (headers headers_nat Earlier)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)
open CheckSig (stackRange Linked)

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s c z u : State} {a p q : Word}
  {capacity next k n : Nat} {H : Heap (Data permissions)}

private theorem half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32 <;> simp (disch := omega)

/-- Reads of the caller that avoid the stack and the status word see the
loaded bytes. -/
theorem AtCheckSig.source (call : AtCheckSig flags pk signature key p q next s z u)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (fit : a.toNat + n ≤ 0x4000000) (stack : DisjointRead low 2768 a n)
    (status : DisjointRead (registers 9) 4 a n) :
    readLE u.mem a n = readLE (flagMemory m empty sig pk) a n := by
  have slot (off : Nat) (k : Nat) (fit : 136 + off + k ≤ 2768) :
      DisjointRead (sp + BitVec.ofNat 64 off) k a n := by
    have := stack.storeField (136 + off) k (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc,
      show low + BitVec.ofNat 64 136 = sp from by decide] at this
  have scratch : DisjointRead low 136 a n := by simpa using stack.storeField 0 136 (by decide)
  have link : DisjointRead (sp - 40) 40 a n := by
    have := stack.storeField 96 40 (by decide)
    rwa [show low + BitVec.ofNat 64 96 = sp - 40 from by decide] at this
  have whole (k : Nat) (fit : k ≤ 2632) : DisjointRead sp k a n := by
    simpa using slot 0 k (by omega)
  have header : DisjointRead (sp + 1984) 24 a n := slot 1984 24 (by decide)
  rw [call.reads a n ⟨(held fit).mono moreLive, scratch, header⟩ (whole 1848 (by decide)) link,
    Eval.pending_read _ ⟨?_, ?_, fun _ => status⟩]
  · exact lock.frame.1 a n ⟨held fit, scratch, whole 2632 (by decide), fun _ => status⟩
  · exact slot (2304 + 36) 4 (by decide)
  exact slot (2304 + 33) 1 (by decide)

private theorem positive {items : Items} {ptr : Word} {bytes : List UInt8}
    {rd wr alive : Word → Prop} (own : StackItems.Owned alive rd wr items)
    (member : (ptr, bytes) ∈ items) : 0 < bytes.length := by
  induction items with
  | nil => simp at member
  | cons item rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact own.1
    exact ih own.2.2 later

/-- The first two payloads lie in the pool, below the stack's headers. -/
theorem payloadRange {items : Items} {ptr : Word} {bytes : List UInt8} {rd wr : Word → Prop}
    (own : StackItems.Owned lockLive rd wr items) (early : Earlier live items)
    (few : items.length ≤ 2000) (member : (ptr, bytes) ∈ items) :
    0x4000000 ≤ ptr.toNat ∧ ptr.toNat + bytes.length ≤ 0x4200000 := by
  have pos : 0 < bytes.length := positive own member
  have free := (own.fresh member).1.2
  have fit := free.1.1
  have inside (i : Nat) (hi : i < bytes.length) :
      StackItems.withItems live items (ptr + BitVec.ofNat 64 i) :=
    .inr ⟨(ptr, bytes), member, by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi⟩
  have first := free.2.2 0 pos
  have last := early _ (inside (bytes.length - 1) (by omega))
  rw [BitVec.add_zero] at first
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
  have low : ¬ptr.toNat < 0x4000000 := fun lt => first (moreLive _ lt)
  omega

/-- A range above or below the helper's stack is apart from it. -/
theorem stackApart (side : a.toNat + n ≤ 0x174e0 ∨ 0x27598 ≤ a.toNat)
    (fit : a.toNat + n ≤ 2 ^ 63) : Apart (stackRange helperStack) (a, n) := by
  have base : (stackRange helperStack).1.toNat = 0x174e0 := by decide
  have ends : (a, n).1.toNat + (a, n).2 ≤ 2 ^ 64 := by
    change a.toNat + n ≤ 2 ^ 64
    omega
  refine Apart.of_reads (separate (by decide) ends ?_)
  exact side.symm.imp id id

/-- An operand on the verifier's stack meets the helper's conditions. -/
theorem operand {i : Nat} {vec ptr : Word} {bytes : List UInt8} (held : Reserved H m)
    (few : next ≤ 2000) (place : vec = headers next + word (24 * i)) (room : i < next)
    (holds : Core.Output.Holds m vec ptr (ptr + word bytes.length) bytes)
    (lo : 0x4000000 ≤ ptr.toNat) (hi : ptr.toNat + bytes.length ≤ 0x4200000) :
    CheckSig.Operand permissions H (stackRange helperStack) m vec ptr bytes := by
  have base := headers_nat few
  have loc : vec.toNat = (headers next).toNat + 24 * i := by
    rw [place, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨readable (by omega), held.owned (by omega), stackApart (.inr (by omega)) (by omega),
    holds.1.1, holds.1.2.1, readable (by omega), held.owned (by omega),
    stackApart (.inr (by omega)) (by omega), ?_, by omega⟩
  exact ShaReply.reads rfl (by omega) holds.2

/-- The conditions of EvalChecksig hold at the interpreter's call. -/
theorem AtCheckSig.request (call : AtCheckSig flags pk signature key p q next s z u)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (small : pk.length ≤ 10000) (few : next ≤ 2000)
    (early : Earlier live [(p, signature), (q, key)])
    (short : signature.length ≤ 520) (held : Reserved H u.mem) (room : H.room u.mem k) :
    CheckSig.Request permissions H u k helperStack (headers next) p (headers next + 24) q data
      (registers 8) coreAMD64TransactionCheckerSlot CheckSig.checkRule (registers 9) (sp + 178)
      flags .base signature key pk := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have base := headers_nat few
  have two : 2 ≤ next := call.stack.fits
  have bound {ptr : Word} {bytes : List UInt8}
      (member : (ptr, bytes) ∈ [(p, signature), (q, key)]) :=
    payloadRange call.stack.storage.2.1 early (by simp) member
  have sigAt := bound (ptr := p) (bytes := signature) (by simp)
  have keyAt := bound (ptr := q) (bytes := key) (by simp)
  have first := call.stack.storage.1 0 (by simp)
  have second := call.stack.storage.1 1 (by simp)
  have above {a : Word} {n : Nat} (hi : 0x2a000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000) :
      readLE u.mem a n = readLE (flagMemory m empty sig pk) a n :=
    call.source lock hi.2
      (separate (by decide) (by omega) (.inl (le_trans (by decide : low.toNat + 2768 ≤ 0x2a000)
        hi.1)))
      (separate (by decide) (by omega)
        (.inl (le_trans (by decide : (registers 9).toNat + 4 ≤ 0x2a000) hi.1)))
  have linked : Linked permissions u.mem := linkedAfter (linkedCode m empty small)
    fun a n hi => above ⟨le_trans (by decide) hi.1, hi.2⟩
  have script : Core.ScriptRange (flagMemory m empty sig pk) data (data + word pk.length) pk :=
    Core.Legacy.Loader.locking (ordered small) small (i := 7) rfl
  have stop : data.toNat + pk.length ≤ 0x174e0 := by
    change 0x10000 + _ ≤ _
    omega
  have table : readLE (flagMemory m empty sig pk) (registers 8) 8 =
      coreAMD64TransactionCheckerSlot :=
    Core.Legacy.Loader.readField (i := 5) (ordered small) rfl
      (Core.SplitScript.apart (by decide))
  have entry : readLE (flagMemory m empty sig pk) coreAMD64TransactionCheckerSlot 8 =
      CheckSig.checkRule :=
    Core.Legacy.Loader.readField (i := imageIndex coreAMD64TransactionCheckerSlot)
      (ordered small) rfl (Core.SplitScript.apart (by decide))
  have link : helperStack + 184#64 = sp - 40 := by decide
  exact {
    pc := call.pc
    top := call.top.trans (by decide)
    direction := call.direction
    user := by rw [link, call.link]; decide
    linked := linked
    room := ⟨by decide, readable (by decide), writable (by decide) (by decide)⟩
    stack := held.owned (by decide)
    requests := room
    link := held.owned (by decide)
    tls := by rw [call.tls]; exact readable (by decide)
    guard := by rw [call.tls]; exact held.owned (by decide)
    guardAway := by rw [call.tls]; exact stackApart (.inl (by decide)) (by decide)
    sigVec := operand held few (i := 0) (by simp [word]) (by omega) (by simpa [word] using first)
      sigAt.1 sigAt.2
    sigArg := call.vectors.1
    sigSmall := short
    keyVec := operand held few (i := 1) rfl (by omega) second
      keyAt.1 keyAt.2
    keyArg := call.vectors.2
    first := call.script.1
    last := call.script.2
    limit := by unfold CheckSig.slack heapLimit; omega
    codeRead := readable (by omega)
    codeOwn := held.owned (by omega)
    codeAway := stackApart (.inl stop) (by omega)
    codeData := ShaReply.reads rfl (by omega) (script.after fun i hi => by
      have loc : (data + word i).toNat = 0x10000 + i := by
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show data.toNat = 0x10000 from rfl]
        omega
      rw [show data.toNat = 0x10000 from rfl] at stop
      have eq := call.source lock (a := data + word i) (n := 1) (by omega)
        (separate (by decide) (by omega) (.inr (by
          rw [show low.toNat = 0x27538 from rfl]
          omega)))
        (separate (by decide) (by omega) (.inl (by
          rw [show (registers 9).toNat = 0x4000 from rfl]
          omega)))
      rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
      simpa [BitVec.zeroExtend, BitVec.truncate] using
        congrArg (BitVec.truncate 8) eq).contents
    flagsArg := by rw [call.mask]; exact Eval.Consensus.move flags
    ecdsa := .inl rfl
    versionArg := by
      rw [show helperStack + 200#64 = sp - 24 from by decide, half, call.version]
      rfl
    checkerArg := call.checker
    method := (call.source lock (by decide) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans table
    methodRead := readable (by decide)
    methodOwn := held.owned (by decide)
    methodAway := stackApart (.inl (by decide)) (by decide)
    entry := (above (by decide)).trans entry
    entryRead := readable (by decide)
    entryOwn := held.owned (by decide)
    entryAway := stackApart (.inr (by decide)) (by decide)
    targetUser := by decide
    errArg := call.status
    errSome := by decide
    errWrite := writable (by decide) (by decide)
    errOwn := held.owned (by decide)
    errAway := stackApart (.inl (by decide)) (by decide)
    errGuard := by
      rw [call.tls]
      exact Apart.of_reads (separate (by decide) (by decide) (by decide))
    errLink := Apart.of_reads (separate (by decide) (by decide) (by decide))
    outArg := call.out
    outWrite := writable (by decide) (by decide)
    outOwn := held.owned (by decide)
    outAway := stackApart (.inr (by decide)) (by decide)
    outGuard := by
      rw [call.tls]
      exact Apart.of_reads (separate (by decide) (by decide) (by decide))
    outLink := Apart.of_reads (separate (by decide) (by decide) (by decide))
    outErr := Apart.of_reads (separate (by decide) (by decide) (by decide)) }

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
