import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.RV64.BaseVerifyAnswer
import BtcLean.Impl.ISA.RV64.SigCacheChecks

/-!
  # The whole RV64 call of the base verifier

  This joins the Verify method of btcd's base verifier with its callees. The
  script code is arbitrary, and so are the transaction, the input, the hash
  type and all addresses. The contract of CheckSignature is an assumption for
  the signature caches that it allows.

  Checked claims:
  * Every run from the entry returns the ECDSA verdict over the legacy
    signature hash of the script code without the signature pushes.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaRecord)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key msg : List UInt8} {method : UInt8} {m : Memory} {msgAt : Word}
  {spent size width : Nat} {s t : State}

/-- The state after the call of CheckSignature. -/
structure Checked (H : GoHeap) (S V : Service) (c : Call) (bit : Word) (spent : Nat)
    (m : Memory) (t : State) : Prop extends Held H S V c spent m t.mem where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64BaseSigVerifierVerifyBase + 210
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The verdict. -/
  bit : t.regs 10 &&& 0xff = bit

/-- What CheckSignature may read beside the record: the bytes outside the stack
area that a runtime call leaves alone. -/
private def Around (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) : Prop :=
  a.Off x ∧ H.Safe a.sp m x

/-- The frame of the method lies below the bytes that CheckSignature reads. -/
private theorem around_frame (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size width) :
    GoFrame p H (c.area S V) c.thread (Around H (c.area S V) m) m m where
  held := frame.held
  aligned := frame.aligned.1
  used := env.used
  guard := ⟨frame.aligned.2.2.2, env.guard.mono fun _ h => h.read,
    env.guard.mono fun _ h => ⟨h.away, h.safe⟩⟩
  bound := env.bound
  mark := env.mark
  off _ h := h.1
  same _ _ := rfl
  safe _ h := h.2

/-- The record in the frame is one for CheckSignature. It names its signature
again as the one for the cache. -/
private theorem record_at (record : Record c.sp c.key (word key.length) (word c.keyCap) c.der
      (word sig.dropLast.length) (word c.derCap) msgAt 32 32 m)
    (env : Env p H S V c code sig key method m) (frame : Frame p H S V c size width)
    (bytes : msg.length = 32 ∧ Deletion.Stored msgAt msg m)
    (own : Span ((c.area S V).Input p H m) msgAt 32) :
    let P : Word → Prop := fun x =>
      p.readable x ∧ (Around H (c.area S V) m x ∨ Near (c.sp + word 56) 104 x)
    EcdsaRecord P m (c.sp + 56) key sig.dropLast msg ∧
      SliceAt P m (c.sp + 56 + 56) sig.dropLast := by
  intro P
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have high := (held.base held.write).1
  change c.sp.toNat + 176 ≤ _ at high
  have lined := frame.aligned.1
  have small {n : Nat} (lt : n < 2 ^ 63) : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have input {b : Word} {n : Nat} (h : Span ((c.area S V).Input p H m) b n) : Span P b n :=
    h.mono fun _ h => ⟨h.read, .inl ⟨h.away, h.safe⟩⟩
  have slice {q ptr : Word} {cap : Nat} {bs : List UInt8} (ptrAt : readLE m q 8 = ptr)
      (sizeAt : readLE m (q + 8) 8 = word bs.length) (capAt : readLE m (q + 16) 8 = word cap)
      (fits : bs.length ≤ cap ∧ cap < 2 ^ 63)
      (there : Span ((c.area S V).Input p H m) ptr bs.length ∧ Deletion.Stored ptr bs m) :
      SliceAt P m q bs :=
    ⟨sizeAt, by rw [capAt, small fits.2]; exact fits, by rw [ptrAt]; exact input there.1,
      by rw [ptrAt]; exact ShaReply.reads rfl (by omega) there.2⟩
  have area := held.high (off := 56) (n := 104) held.read (by change 56 + 104 ≤ 176; decide)
  have near := Near.span area
  have split (i j : BitVec 64) : c.sp + 56 + i + j = c.sp + (56 + i + j) := by
    simp only [BitVec.add_assoc]
  have flat (i : BitVec 64) : c.sp + 56 + i = c.sp + (56 + i) := BitVec.add_assoc _ _ _
  refine ⟨?_, slice (ptr := c.der) (cap := c.derCap) (by rw [flat]; exact record.again.1)
    (by rw [split]; exact record.again.2.1) (by rw [split]; exact record.again.2.2) env.caps.1
    env.derAt⟩
  exact {
    aligned := by
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega
    span := ⟨area.1, fun i hi => ⟨area.2 i hi, .inr (near.2 i hi)⟩⟩
    kind := by
      have := congrArg (BitVec.truncate 8) record.tag
      simpa [readLE] using this
    key := slice (ptr := c.key) (cap := c.keyCap) (by rw [flat]; exact record.key.1)
      (by rw [split]; exact record.key.2.1) (by rw [split]; exact record.key.2.2) env.caps.2
      env.keyAt
    der := slice (ptr := c.der) (cap := c.derCap) (by rw [flat]; exact record.der.1)
      (by rw [split]; exact record.der.2.1) (by rw [split]; exact record.der.2.2) env.caps.1
      env.derAt
    hash := slice (ptr := msgAt) (cap := 32) (by rw [flat]; exact record.msg.1)
      (by rw [split, bytes.1]; exact record.msg.2.1) (by rw [split]; exact record.msg.2.2)
      (by rw [bytes.1]; decide) (by rw [bytes.1]; exact ⟨own, bytes.2⟩)
    caps := by
      refine ⟨?_, ?_, ?_⟩
      · rw [flat, show readLE m (c.sp + (56 + 24)) 8 = _ from record.key.2.2, small env.caps.2.2]
        exact env.caps.2.2
      · rw [flat, show readLE m (c.sp + (56 + 48)) 8 = _ from record.der.2.2, small env.caps.1.2]
        exact env.caps.1.2
      rw [flat, show readLE m (c.sp + (56 + 96)) 8 = _ from record.msg.2.2]
      decide }

/-- From the entry of CheckSignature to its return. -/
theorem Submitted.check (at_ : Submitted p H S V c key sig.dropLast msg msgAt spent m t)
    (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size sig.length) (room : spent + V.fee ≤ H.room m)
    (checks : SigCache.Checks p lib H V) :
    Served p lib (Checked H S V c (verdict key sig.dropLast msg) (spent + V.fee) m) t := by
  have here := env.after frame at_.step
  have inner := around_frame here frame
  have nest := inner.nest (k := 0) (d := (c.area S V).depth) (top := 0) 56 104 (by omega)
    (by omega) (by change 56 + 104 ≤ 176; decide) rfl
  rw [show (c.area S V).sp - word 0 = c.sp from BitVec.sub_zero _] at nest
  obtain ⟨record, again⟩ := record_at at_.record here frame at_.bytes at_.own
  have sub {x : Word} (h : (c.area S V).Input p H t.mem x) :
      Around H (c.area S V) t.mem x ∨ Near (c.sp + word 56) 104 x := .inl ⟨h.away, h.safe⟩
  have text {x : Word × Array (BitVec 8)} (mem : x ∈ texts) :
      Linked p (fun x => Around H (c.area S V) t.mem x ∨ Near (c.sp + word 56) 104 x) t.mem x := by
    obtain ⟨span, image⟩ := here.loaded x mem
    exact ⟨frame.code x mem, ⟨span.1, fun i hi => .inl ⟨(frame.text mem).2 i hi, span.2 i hi⟩⟩,
      image⟩
  have short : key.length ≤ 520 ∧ sig.dropLast.length < 520 := by
    refine ⟨env.short, ?_⟩
    have := frame.limit
    rw [List.length_dropLast]
    by_cases empty : sig.length = 0 <;> omega
  refine (checks _ t key sig.dropLast msg (c.area S V).depth (text (.tail _ (.head _)))
    (text (.tail _ (.tail _ (.head _))))
    { code := text (.tail _ (.tail _ (.tail _ (.head _))))
      image := fun x mem => ⟨(here.image.2 x mem).1.read, sub (here.image.2 x mem).1,
        (here.image.2 x mem).2⟩
      barrier := ⟨here.barrier.1.mono fun _ h => h.read, here.barrier.1.mono fun _ => sub,
        here.barrier.2⟩ }
    (by rw [at_.stack, at_.thread]; exact nest)
    (by change _ ≤ 240 + S.depth + V.depth; omega) at_.pc (by rw [at_.back]; decide)
    (by rw [at_.cache]; exact here.cache.2.now (fun _ => sub) fun _ _ => rfl)
    (by rw [at_.arg]; exact record) (by rw [at_.arg]; exact again) here.parsed short at_.bytes.1
    (by have := at_.step.grown.room; omega)).mono fun w reply => ?_
  have kept (x : Word) (safe : H.Safe c.sp t.mem x) : w.mem x = t.mem x :=
    reply.kept x (by rw [at_.stack]; exact safe)
  exact {
    toHeld := at_.toHeld.after ⟨reply.grown, fun x safe _ => kept x safe⟩ fun i hi _ =>
      kept _ (here.used.area.2 i hi)
    pc := reply.back.1.trans at_.back
    stack := reply.back.2.1.trans at_.stack
    thread := reply.back.2.2.trans at_.thread
    bit := reply.bit }

/-- From the return of CheckSignature to the return of the method. -/
theorem Checked.leave {bit : Word} (at_ : Checked H S V c bit spent m t)
    (env : Env p H S V c code sig key method m) (frame : Frame p H S V c size width) :
    Served p lib (Answer H S V c bit spent m) t := by
  have held := frame.held
  have here := env.after frame at_.step
  have base := (held.base held.read).field 0 8 (by change 0 + 8 ≤ 176; decide)
  rw [show (c.area S V).sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _] at base
  have back := proofLeaveBase (r := t.regs) (m := t.mem) (here.loaded _ (.head _)).2
    (frame.code _ (.head _)) at_.stack at_.link frame.even ⟨frame.aligned.1, base⟩
  rw [← at_.pc] at back
  obtain ⟨_, w, path, _, jump, wpc, wsp, wg, wmem, w10⟩ := back
  refine .code (path.tail jump) (.done ?_)
  exact {
    pc := wpc
    stack := wsp
    thread := wg.trans at_.thread
    bit := by rw [w10]; exact at_.bit
    step := by rw [wmem]; exact at_.step
    link := by rw [wmem]; exact at_.caller }

/-- The digest that the method checks. -/
def signed (c : Call) (code sig : List UInt8) (method : UInt8) (m : Memory) : List UInt8 :=
  (legacyBody (findAndDelete code (pushEncoding sig)) (Spend.TxRead.body m (c.vm + 8)) c.index
    method.toUInt32).val

/-- What one call takes from the heap at most. -/
def callCost (H : GoHeap) (S V : Service) (c : Call) (code sig : List UInt8) (m : Memory) : Nat :=
  Removal.callCost H code sig +
    Legacy.callCost H S (findAndDelete code (pushEncoding sig)).length m (c.vm + 8) + V.fee

/-- Every run from the entry returns the ECDSA verdict over the legacy
signature hash. The script code must parse, as btcd's engine checks before it
runs a script. -/
theorem verify_run (entry : Entry c s) (env : Env p H S V c code sig key method s.mem)
    (frame : Frame p H S V c code.length sig.length) (parses : Spend.Parses code)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : callCost H S V c code sig s.mem ≤ H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (checks : SigCache.Checks p lib H V) :
    Served p lib (Answer H S V c (verdict key sig.dropLast (signed c code sig method s.mem))
      (callCost H S V c code sig s.mem) s.mem) s := by
  unfold callCost at room
  have short : (findAndDelete code (pushEncoding sig)).length ≤ code.length := by
    unfold findAndDelete
    split
    · exact le_rfl
    exact Script.findAndDeleteFrom_length_le _ _
  refine (entry.remove env frame (by omega) moves alloc).bind fun t removed => ?_
  refine (removed.digest env frame short (parses.deleted frame.limit) valid (by omega) moves alloc
    make copies hashes).bind fun u digested => ?_
  refine Served.block (digested.submit env frame) fun v submitted => ?_
  exact (submitted.check env frame room checks).bind fun w checked => checked.leave env frame

/-- When the memory holds the spending transaction and the last signature byte
is the hash type, the verdict is the signature check of the Script rules. -/
theorem verdict_checkEcdsa {ctx : Script.SpendContext} (last : sig.getLast? = some method)
    (body : Spend.TxRead.body m (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index) :
    verdict key sig.dropLast (signed c code sig method m) =
      if ctx.checkEcdsa sig key (Script.ecdsaScriptCode .base code sig) .base then 1 else 0 := by
  unfold verdict signed Script.SpendContext.checkEcdsa
  rw [last, body, index]
  rfl

end BtcLean.Impl.ISA.RV64.BaseVerify
