import BtcLean.Impl.ISA.RV64.OpCheckSigEnv
import BtcLean.Impl.ISA.RV64.ParserRun
import BtcLean.Impl.ISA.RV64.VerifierObject

/-!
  # The base verifier in the frame of the RV64 CHECKSIG opcode

  The opcode keeps the verifier in its own frame and calls the Verify method
  through a small wrapper. This module derives the entry condition of that
  method from the facts of the opcode call.

  Checked claims:
  * A byte of the frame above a callee is an input of that callee.
  * The object that the constructor wrote holds the fields of the receiver.
  * The facts of the opcode call give the facts of the Verify method.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.SigParse (Object Bytes)

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {c : Call}
  {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8} {m heap : Memory}
  {k d n off : Nat}

/-- A byte of the caller's frame above the argument slots of a callee is an
input of that callee. -/
theorem own_input (held : a.Held p H) (used : a.Used H m) (deep : k + d ≤ a.depth)
    (low : n ≤ k + off) (high : off < a.top) :
    (a.callee k d n).Input p H m (a.sp + word off) where
  read := (held.base held.read).2 off high
  away := by
    have floor := held.deep
    have bound := (held.base held.write).1
    change d + n ≤ (a.sp + word off - (a.sp - word k - word d)).toNat
    rw [BitVec.sub_sub, word, word, word, ← BitVec.ofNat_add, ← word, ← word, BitVec.toNat_sub,
      StackArea.below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  safe := held.safe (used.area.2 off high) (by omega)

/-- The addresses of the call of the Verify method. The wrapper uses 24 bytes
between the two frames. -/
def Call.verify (c : Call) (sp : Word) : BaseVerify.Call where
  sp := sp - word 184
  thread := c.thread
  back := btcdRV64SigVerifierVerifyBase + 68
  ptr := sp + word 440
  vm := c.vm
  src := c.cur.src
  cap := c.cur.cap - c.cur.sep
  sig := c.slices.sig
  der := c.slices.sig
  derCap := c.slices.sigCap
  key := c.slices.key
  keyCap := c.slices.keyCap
  index := c.index

/-- A read of four bytes has no higher bits. -/
theorem four_small (m : Memory) (x : Word) : (readLE m x 4).toNat < 2 ^ 32 := by
  have byte (b : BitVec 8) (k : Nat) (hk : k ≤ 24) :
      (b.zeroExtend 64 <<< k).toNat < 2 ^ 32 := by
    have small := b.isLt
    have shift : b.toNat * 2 ^ k ≤ 255 * 2 ^ 24 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hk)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
    exact (Nat.mod_le _ _).trans_lt (by omega)
  simp only [readLE, BitVec.toNat_or]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by decide)
    (byte _ _ (by decide))) (byte _ _ (by decide))) (byte _ _ (by decide))) (byte _ _ (by decide))

/-- A four-byte read that agrees with a byte in its low half is that byte. -/
theorem method_word {x : Word} (small : x.toNat < 2 ^ 32)
    (same : x.truncate 32 = (method.toBitVec.zeroExtend 64).truncate 32) :
    x = method.toBitVec.zeroExtend 64 := by
  have eq := congrArg BitVec.toNat same
  have byte := method.toBitVec.isLt
  simp only [BitVec.toNat_setWidth] at eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The object of the constructor holds the fields of the receiver. -/
theorem receiver (object : Object false c.vm c.slices c.cur key.length sig.length script.length
      method (a.sp + word 432) m) :
    BaseVerify.Receiver (c.verify a.sp) (script.drop c.cur.sep) sig key method m := by
  obtain ⟨_, r, fields, words, last⟩ := object
  have base : a.sp + word 432 + 8 = a.sp + word 440 := BitVec.add_assoc _ _ _
  rw [base] at words last
  have at_ (i : Nat) (hi : i < 13) := words i hi
  have first := at_ 0 (by decide)
  rw [show a.sp + word 440 + word (8 * 0) = a.sp + word 440 from BitVec.add_zero _] at first
  exact {
    engine := first.trans fields.engine
    sigAt := ⟨(at_ 1 (by decide)).trans fields.sigAt.1, (at_ 2 (by decide)).trans fields.sigAt.2.1⟩
    derAt := ⟨(at_ 4 (by decide)).trans fields.derAt.1,
      (at_ 5 (by decide)).trans (fields.derAt.2.1.trans (by rw [List.length_dropLast])),
      (at_ 6 (by decide)).trans fields.derAt.2.2⟩
    keyAt := ⟨(at_ 7 (by decide)).trans fields.keyAt.1, (at_ 8 (by decide)).trans fields.keyAt.2.1,
      (at_ 9 (by decide)).trans fields.keyAt.2.2⟩
    scriptAt := ⟨(at_ 10 (by decide)).trans fields.codeAt.1,
      (at_ 11 (by decide)).trans (fields.codeAt.2.1.trans (by rw [List.length_drop])),
      (at_ 12 (by decide)).trans fields.codeAt.2.2⟩
    method := method_word (four_small _ _) (last.trans (by rw [fields.method])) }

/-- The permissions of the opcode call give those of the Verify method. -/
theorem Frame.verify (frame : Frame p H S V E a c script sig key) :
    BaseVerify.Frame p H S V (c.verify a.sp) (script.drop c.cur.sep).length sig.length where
  even := by
    change (btcdRV64SigVerifierVerifyBase + 68) &&& ~~~1 = btcdRV64SigVerifierVerifyBase + 68
    decide
  aligned := by
    have floor := frame.place.held.deep
    have deep := frame.deep
    have lined := frame.place.aligned
    refine ⟨?_, ?_, lined.2.2, lined.2.1⟩
    · change (a.sp - word 184).toNat % 8 = 0
      rw [StackArea.below_nat (by omega)]
      omega
    change (a.sp + word 440).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  held := frame.place.held.callee (by have := frame.deep; omega) (by omega)
  deep := frame.hash
  room := by
    have room := frame.fits.room
    have cut := frame.fits.cut
    rw [List.length_drop]
    change script.length - c.cur.sep ≤ c.cur.cap - c.cur.sep ∧ c.cur.cap - c.cur.sep < 2 ^ 63
    omega
  small := by
    have small := frame.small
    rw [List.length_drop]
    omega
  limit := frame.limit.1
  code := fun t mem => frame.code t (List.mem_append_right _ mem)

/-- The facts of the opcode call and the object in its frame give the facts of
the Verify method. -/
theorem Env.verify (env : Env p H S V E a c flags script sig key m)
    (frame : Frame p H S V E a c script sig key)
    (object : Object false c.vm c.slices c.cur key.length sig.length script.length
      method (a.sp + word 432) m) (parsed : key.length ≠ 32) :
    BaseVerify.Env p H S V (c.verify a.sp) (script.drop c.cur.sep) sig key method m := by
  have held := frame.place.held
  have deep := frame.deep
  have top := frame.top
  have floor := held.deep
  have wide {b : Word} {l : Nat} (h : Span (a.Input p H m) b l) :
      Span (((c.verify a.sp).area S V).Input p H m) b l :=
    h.mono fun _ h => h.callee held (k := 184) (d := 240 + S.depth + V.depth) (n := 176)
      (by omega) (by omega)
  have engine (off n : Nat) (fits : off + n ≤ 440) :
      Span (((c.verify a.sp).area S V).Input p H m) (c.vm + BitVec.ofNat 64 off) n :=
    wide (env.engine.field off n fits)
  exact {
    used := env.used.callee held (by omega) (by omega)
    guard := wide env.guard
    bound := by
      have bound := env.bound
      change _ ≤ (a.sp - word 184).toNat
      rw [StackArea.below_nat (by omega)]
      change (readLE m (c.thread + 16) 8).toNat + _ ≤ _
      omega
    mark := env.mark
    object := ⟨(held.high (off := 440) (n := 112) held.write (by omega)).1, fun i hi => by
      change (StackArea.callee a 184 _ 176).Input p H m (a.sp + word 440 + word i)
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact own_input held env.used (by omega) (by omega) (by omega)⟩
    receiver := receiver object
    scriptAt := ⟨wide (env.cursor.code frame.fits).1, (env.cursor.code frame.fits).2⟩
    sigAt := ⟨wide env.sigAt.1, env.sigAt.2⟩
    derAt := ⟨wide env.sigAt.dropLast.1, env.sigAt.dropLast.2⟩
    keyAt := ⟨wide env.keyAt.1, env.keyAt.2⟩
    caps := ⟨⟨by rw [List.length_dropLast]; exact (Nat.sub_le _ _).trans frame.caps.1.1,
      frame.caps.1.2⟩, frame.caps.2⟩
    short := frame.limit.2
    tx := Legacy.spans_mono (fun _ h => h.callee held (k := 184) (d := 240 + S.depth + V.depth)
      (n := 176) (by omega) (by omega)) env.tx
    lined := env.lined
    sized := env.sized
    index := ⟨engine 72 8 (by decide), env.index⟩
    cache := ⟨engine 88 8 (by decide), env.cache.now (fun _ h => h.callee held (k := 184)
      (d := 240 + S.depth + V.depth) (n := 176) (by omega) (by omega)) fun _ _ => rfl⟩
    parsed := parsed
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := env.tables
    barrier := ⟨wide env.barrier.1, env.barrier.2⟩
    flag := ⟨env.scalar.1.callee held (k := 184) (d := 240 + S.depth + V.depth) (n := 176)
      (by omega) (by omega), env.scalar.2⟩
    types := fun t mem => ⟨wide (env.types t (.tail _ mem)).1, (env.types t (.tail _ mem)).2⟩
    loaded := fun t mem => by
      obtain ⟨span, image⟩ := env.code t (List.mem_append_right _ mem)
      exact ⟨span.mono fun _ safe => held.safe safe (by omega), image⟩
    image := ⟨fun x mem => ⟨(env.images.1 x mem).1.callee held (k := 184)
        (d := 240 + S.depth + V.depth) (n := 176) (by omega) (by omega), (env.images.1 x mem).2⟩,
      fun x mem => ⟨(env.image x mem).1.callee held (k := 184) (d := 240 + S.depth + V.depth)
        (n := 176) (by omega) (by omega), (env.image x mem).2⟩⟩ }

end BtcLean.Impl.ISA.RV64.OpCheckSig
