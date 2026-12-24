import BtcLean.Impl.ISA.RV64.VerifyStackOpcode
import BtcLean.Impl.ISA.RV64.VerifyStackOperands
import BtcLean.Impl.ISA.RV64.VerifyScriptAnswers
import BtcLean.Impl.ISA.RV64.VerifyScriptStored

/-!
  # OP_CHECKSIG after a pushed key

  The handler of OP_CHECKSIG finds the signature of the unlocking script and
  the key that the locking script pushed. This module follows the handler to
  the signature helper and collects what the helper needs.

  Checked claims:
  * The static image survives both interpreter calls.
  * The two operands stay owned, with the array and the reader's buffer.
  * The handler passes the locking script, the flags and the operands on.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers payload Earlier reader signatureBuffer)
open StackItems (Items withRegion)
open Eval (chargedOffset charged)
open Eval.Payload.Sequence (Position Context Table protect)
open VerifySequenceFixture (live kept imageIndex executable)
open VerifySequencePool (permissions respond index)
open VerifyWitness (sp low away)
open Verify (child)
open KeyHash (ScriptImage StackRoom SignatureStore SigCall staticByte LoopFrame CheckArgs)

set_option maxRecDepth 65536

variable {s t z : State} {sig pk : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {token : Script.Token} {array fresh p q : Word}
  {capacity room : Nat} {items : Items} {signature : List UInt8}

/-- The locking interpreter's flags, as the signature helper sees them. -/
def flagFrame (flags : Flags) : LoopFrame where
  flags := KeyHash.Bip66.argument flags
  reserved := live
  sub := fun _ h => h
  caller := fun _ _ => True
  read := fun _ _ _ => trivial
  charge := fun _ _ => trivial

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The unlocking script occupies its own page, so the static image is the
one that belongs to the locking script. -/
theorem AtLock.image (h : AtLock flags sig pk tokens array capacity items t) :
    ScriptImage pk t.mem := by
  intro a loc
  unfold staticByte at loc
  have span : Span live a 1 := VerifySequenceFixture.keptRegion (by omega)
  have gap {b : Word} {k : Nat} (h : 0x4000 ≤ b.toNat ∧ b.toNat + k ≤ 0x4800 ∨
      0x4900 ≤ b.toNat ∧ b.toNat + k ≤ 0x8000) : DisjointRead b k a 1 :=
    away (by omega)
  have same : readLE t.mem a 1 = readLE (memory sig pk) a 1 := by
    refine h.keep a 1 ⟨span, gap (by decide), gap (by decide), gap (by decide),
      fun _ => (gap (by decide) : DisjointRead 0x4000 4 a 1)⟩
  apply KeyHash.byte_of_read
  rw [same]
  exact SplitScript.frame _ _ _ _ (SplitScript.apart (by omega))

/-- The interpreter's writes miss the static image. -/
theorem image_after {stop cursor buf : Word} {cap n : Nat} {stack : Items}
    (h : AtLock flags sig pk tokens array capacity items t)
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      stop t.regs t.mem stack fresh room buf cap cursor z n) : ScriptImage pk z.mem := by
  refine h.image.after fun a loc => ?_
  unfold staticByte at loc
  have span : Span live a 1 := VerifySequenceFixture.keptRegion (by omega)
  have gap {b : Word} {k : Nat} (h : 0x4000 ≤ b.toNat ∧ b.toNat + k ≤ 0x4800 ∨
      0x4900 ≤ b.toNat ∧ b.toNat + k ≤ 0x8000) : DisjointRead b k a 1 :=
    away (by omega)
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := h.call
  have none : t.regs 15 = sp + 344 := data
  have err : t.regs 16 = 0x4000 := status
  have same := at'.frame.prior.field (span.mono moreLive) (gap (by decide))
    ⟨gap (by decide), by rw [none]; exact gap (by decide), by rw [none]; exact gap (by decide),
      fun _ => by rw [err]; exact gap (by decide)⟩
    (by rw [dst]; exact gap (by decide)) 0 1 le_rfl
  rw [show a + word 0 = a by simp [word]] at same
  exact KeyHash.byte_of_read same

/-- The handler's state at OP_CHECKSIG with the arguments of the helper. -/
structure AtCheckSig [room : StackRoom (BitVec 64)]
    (script signature key : List UInt8) (p q array : Word)
    (flags : Flags) (z t : State) : Prop where
  /-- The handler reaches the helper without a request. -/
  path : CheckedTrace permissions z t
  /-- The helper owns its arguments and may use its buffer. -/
  call : SigCall script signature key p q array (flagFrame flags).flags t
  /-- The return address is the instruction after the call. -/
  link : t.regs 1 = coreRV64EvalScriptBase + 7352
  /-- The handler writes the two outgoing pointers and the result byte. -/
  mem : t.mem = KeyHash.sigMemory z.mem
  /-- The interpreter's registers stay available. -/
  loop : Eval.Dup.LoopRegs z.regs t.regs
  /-- The depth factor stays available. -/
  inverse : t.regs 20 = 0xaaaaaaaaaaaaaaab
  /-- The result byte starts as success. -/
  result : readLE t.mem (child sp + 202) 1 = 1

/-- The handler of OP_CHECKSIG passes both operands to the helper. -/
theorem AtLock.checkSig {n : Nat} (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (nonempty : 0 < pk.length)
    {c : State} {cursor : Word} {key : List UInt8} {index cap : Nat}
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word pk.length) t.regs t.mem [(p, signature), (q, key)] fresh room
      (reader cap) cap cursor c index)
    (early : Earlier live [(p, signature), (q, key)]) (place : fresh = headers room)
    (enough : 2 ≤ room) (most : room ≤ 2000) (signed : 0 < signature.length)
    (change : z.mem = charged c.mem (child sp) n) (held : Eval.DispatchRegs 172 n c.regs z.regs)
    (pc : z.pc = 0 + coreRV64EvalScriptBase + chargedOffset 172) :
    letI : StackRoom (BitVec 64) := ⟨room, reader cap, cap, enough, most⟩
    ∃ u, AtCheckSig pk signature key p q fresh flags z u := by
  let _ : StackRoom (BitVec 64) := ⟨room, reader cap, cap, enough, most⟩
  have ctx := h.context small nonempty
  obtain ⟨_, _, dst, _, bits, checker, _, data, status, _⟩ := h.call
  have err : t.regs 16 = 0x4000 := status
  obtain ⟨script, size, storage, bound, consts⟩ := at'.frame.constants
  obtain rfl := Eval.storage_unique storage ctx.prog.storage bound
    (lt_of_le_of_lt small (by decide))
  have base := image_after h at'
  have image : ScriptImage pk z.mem := by
    refine base.after fun a loc => KeyHash.byte_of_read ?_
    unfold staticByte at loc
    rw [change, charged]
    exact DisjointRead.read_store (away (by
      have : (child sp + 72).toNat = 0x76a8 := rfl
      omega)) ..
  have slot {off : Word} (safe : DisjointRead (child sp + 72) 8 (child sp + off) 8) :
      readLE z.mem (child sp + off) 8 = readLE c.mem (child sp + off) 8 := by
    rw [change, charged]
    exact safe.read_store ..
  have top {a : Word} (safe : DisjointRead (child sp + 72) 8 a 8) :
      readLE z.mem a 8 = readLE c.mem a 8 := by
    rw [change, charged]
    exact safe.read_store ..
  obtain ⟨⟨stk, gp, tp, obj, _, stat⟩, _, _, _, last⟩ := at'.regs
  have keep := fun j (hj : j ∉ [8, 11, 12, 13, 14, 15]) =>
    held.2.2 j hj (fun no => absurd no (by decide))
  obtain ⟨code, ex⟩ := KeyHash.ScriptImage.interpreter image small
  have inv := KeyHash.ScriptImage.factor image small
  obtain ⟨first, finish, _⟩ := at'.stack.header
  rw [dst] at first finish
  have start : z = ⟨coreRV64EvalScriptBase + 2240, z.regs, z.mem⟩ := by
    cases z
    simp only at pc ⊢
    rw [pc]
    rfl
  obtain ⟨u, path, pc1, head, length, factor, loop1, mem1⟩ :=
    KeyHash.selectSig code ex (((keep 9 (by decide)).trans obj).trans dst)
      ((top (away (by decide))).trans first)
      ((top (away (by decide))).trans finish) inv
  obtain ⟨v, steps, site, values, save, written⟩ :=
    KeyHash.sigSetup (mem1 ▸ code) ex ((loop1 2 (by decide)).trans ((keep 2 (by decide)).trans stk))
      head length ((loop1 19 (by decide)).trans ((keep 19 (by decide)).trans (stat.trans err)))
  have here1 : u = ⟨coreRV64EvalScriptBase + 7310, u.regs, u.mem⟩ := by rw [← pc1]
  rw [← here1] at steps
  rw [← start] at path
  have image1 := (image.trace path).trace steps
  rw [written] at image1
  obtain ⟨code2, _⟩ := KeyHash.ScriptImage.interpreter image1 small
  have same : ∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27], v.regs j = z.regs j :=
    fun j hj => (save.1 j hj).trans (loop1 j hj)
  obtain ⟨w, jump, args, hold, memw⟩ :=
    KeyHash.sigJump code2 ex ((same 2 (by decide)).trans ((keep 2 (by decide)).trans stk))
      ((same 27 (by decide)).trans ((keep 27 (by decide)).trans last)) values
  rw [← written, ← site] at jump
  have all := (path.trans steps).trans jump
  rw [mem1] at args memw
  rw [(same 21 (by decide)).trans ((keep 21 (by decide)).trans at'.version)] at args
  have image2 := image.trace all
  obtain ⟨pcw, link, topw, _, ⟨sigAt, keyAt, startAt, dataAt, flagAt, checkAt⟩, stopAt, verAt,
    statusAt, resultAt, one⟩ := args
  obtain ⟨_, s48, s56, s80, s88⟩ := consts
  have held24 {a : Word} {k : Nat} (one : DisjointRead (child sp) 8 a k)
      (two : DisjointRead (child sp + 8) 8 a k) (three : DisjointRead (child sp + 202) 1 a k)
      (four : DisjointRead (child sp + 72) 8 a k) : readLE w.mem a k = readLE c.mem a k := by
    rw [memw, KeyHash.sigMemory, KeyHash.sigStack, KeyHash.sigPointer, three.read_store,
      store64, one.read_store, two.read_store, change, charged, four.read_store]
  refine ⟨w, all, ⟨⟨nonempty, small⟩, ⟨pcw, topw, sigAt, keyAt, ?_, stopAt, ?_, ?_, verAt, ?_, ?_⟩,
    image2, ?_, ?_, ?_⟩, link, memw, ?_, ?_, one⟩
  · exact startAt.trans ((slot (away (by decide))).trans s48)
  · exact flagAt.trans ((slot (away (by decide))).trans (s56.trans bits))
  · exact checkAt.trans ((slot (away (by decide))).trans (s88.trans checker))
  · rw [← topw]; exact statusAt
  · rwa [topw] at resultAt
  · have old := operands at' dst enough most signed
    refine old.after (fun i hi => ?_) fun a k _ sep => ?_
    · have gap {b : Word} {n : Nat} (safe : DisjointRead b n (sp + 56) 24) :=
        safe.field i 8 hi
      exact held24 (gap (away (by decide))) (gap (away (by decide))) (gap (away (by decide)))
        (gap (away (by decide)))
    · exact held24 (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
        (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
  · have guard := at'.frame.check.2.2.2.2.2.1
    exact (held24 (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))).trans guard
  · intro _ a k span
    have own : BtcLean.Impl.ISA.Barrier.Private
        (protect live [(p, signature), (q, key)] fresh room) KeyHash.codeBuffer pk.length := by
      apply EngineWitness.interval (lt_of_le_of_lt (Nat.add_le_add_left small _) (by decide)).le
      intro x lo _ taken
      rw [place] at taken
      have below := early.belowReader (by simp) most x taken
      change 0x4700000 ≤ x.toNat at lo
      omega
    exact own.apart span
  · exact fun j hj => (hold.1 j hj).trans (same j hj)
  · exact hold.2.trans (save.2.trans factor)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
