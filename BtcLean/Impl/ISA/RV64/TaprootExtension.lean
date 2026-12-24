import BtcLean.Impl.ISA.RV64.TaprootFlag

/-!
  # The BIP342 extension in the btcd BIP341 message on RV64

  For a script path spend writeDigestExtensions appends the leaf hash, the key
  version and the position of the last executed code separator. It calls the
  buffer's Write through the method table of its io.Writer.

  Checked claims:
  * The message is extended by the encoding of the extension.
  * The caller continues with a nil error and with the words of its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link back : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start m : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Inner p H sp g depth I start o
local notation "outer" => passed o back (located link q o v kind i start)
local notation "fields" => (72, 8, q) :: passed o back (located link q o v kind i start)

/-- The method table of the buffer holds the entry of Write. -/
private theorem method (tab : Mapped btcdRV64WriterITabBase btcdRV64WriterITab m) :
    readLE m (btcdRV64WriterITabBase + 24) 8 = btcdRV64BufferWriteBase :=
  (Text.readText (by decide) tab 24 8 (by decide)).trans (by decide +kernel)

/-- The entry can be read. -/
private theorem entry (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    DataAccess p.readable (btcdRV64WriterITabBase + 24) 8 :=
  ⟨by decide, (env.constants (btcdRV64WriterITabBase, btcdRV64WriterITab)
    (by simp [constants])).1.field 24 8 (by decide)⟩

/-- The callee passes the leaf hash. -/
private theorem passLeaf (h : At (there + 54) outer cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = q)
    (table : s.regs 11 = btcdRV64WriterITabBase) (last : s.regs 12 = o) {x : ScriptPathExtension}
    (some : ext = some x) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteBase fields cost size msg u ∧ u.regs 1 = there + 80 ∧
        u.regs 10 = o ∧ u.regs 11 = readLE start (q + 32) 8 ∧ u.regs 12 = 32 ∧
        32 ≤ (u.regs 13).toNat := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  dsimp only at text ex
  have options := env.inputs.options
  have ptr := field options.object options.aligned 32 8 (by decide) (.inr rfl) rfl
  have len := field options.object options.aligned 40 8 (by decide) (.inr rfl) rfl
  have cap := field options.object options.aligned 48 8 (by decide) (.inr rfl) rfl
  have slice := (options.leaf x some).1
  have total := slice.size
  have enough := slice.room
  rw [BitVec.add_assoc] at total enough
  have tab := env.constants (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat linked 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_
  have later : ∀ f ∈ (72, 8, q) :: (80, 8, btcdRV64WriterITabBase) :: (0, 8, back) ::
      Fields.lowered 64 (located link q o v kind i start), f ∈ fields := by
    intro f mem
    simp only [passed, List.mem_cons] at mem ⊢
    tauto
  rv_window text ex
  simp only [h.stack, last]
  refine keep (seat.forget later) linked 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q1 seat text => ?_
  have last' : ∀ f ∈ (88, 8, o) :: (72, 8, q) :: (0, 8, back) ::
      Fields.lowered 64 (located link q o v kind i start), f ∈ (88, 8, o) :: (72, 8, q) ::
      (80, 8, btcdRV64WriterITabBase) :: (0, 8, back) ::
      Fields.lowered 64 (located link q o v kind i start) := by
    intro f mem
    simp only [List.mem_cons] at mem ⊢
    tauto
  rv_window text ex
  simp only [h.stack, table]
  refine keep (seat.forget last') linked 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_
  rv_window text ex
  have frame := seat.locals.frame
  simp only [arg, table, last]
  rw [show readLE q2 (q + 32) 8 = _ from frame.read ptr.2,
    show readLE q2 (q + 40) 8 = _ from frame.read len.2,
    show readLE q2 (q + 48) 8 = _ from frame.read cap.2, method (tab.now frame)]
  refine ⟨entry env, ptr.1, len.1, cap.1, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun f mem => ?_, h.short⟩, rfl, rfl, rfl,
    total, enough⟩
  simp only [passed, List.mem_cons] at mem ⊢
  tauto

/-- The callee asks for one byte. -/
private theorem askByte (h : At (there + 80) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 11 = 0) :
    CheckedArrives p s fun u =>
      At btcdRV64NewObjectTrampolineBase fields cost size msg u ∧ u.regs 1 = there + 96 ∧
        u.regs 10 = GoType.one.base := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  dsimp only at text ex
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl⟩

/-- The callee stores the key version in the new byte and passes it. -/
private theorem passVersion {k : Word} (h : At (there + 96) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = k)
    (own : GoLocals.Fresh p H ⟨sp, depth, 344⟩ I start s.mem [(k, 1)])
    (apart : ∀ ptr cap, GoBuffer p H ⟨sp, depth, 344⟩ I start o ptr cap msg s.mem →
      Clear (GoBuffer.objects o ptr cap) k 1) {x : ScriptPathExtension} (some : ext = some x) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteBase fields cost size msg u ∧ u.regs 1 = there + 124 ∧
        u.regs 10 = o ∧ u.regs 11 = k ∧ u.regs 12 = 1 ∧ u.regs 13 = 1 ∧
        Source p H ⟨sp, depth, 344⟩ u.mem k 1 ∧ ShaReply.argument u.mem k 1 = [x.keyVersion] ∧
        ∀ ptr cap, GoBuffer p H ⟨sp, depth, 344⟩ I start o ptr cap msg u.mem →
          Clear (GoBuffer.objects o ptr cap) k 1 := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have frame := h.seat.locals.frame
  have text := linked.now frame
  have ex := linked.1
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 72) 8 = q := h.know (72, 8, _) (by field_mem)
  have bytes := options.object.field 56 1 (by decide)
  have key : readLE s.mem (q + 56) 1 = x.keyVersion.toBitVec.zeroExtend 64 := by
    rw [show readLE s.mem (q + 56) 1 = _ from frame.read (bytes.mono fun _ h => h.2),
      ← (options.leaf x some).2.1]
    simp [readLE]
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  rv_window text ex
  simp only [h.stack, object, key, arg]
  refine ⟨h.get (by decide), ⟨Nat.mod_one _, bytes.mono fun _ h => h.1⟩,
    ⟨Nat.mod_one _, own.write⟩, ?_⟩
  obtain ⟨heap, same⟩ : ∃ heap, heap =
      storeLE 1 s.mem k (x.keyVersion.toBitVec.zeroExtend 64) := ⟨_, rfl⟩
  have value : ShaReply.argument heap k 1 = [x.keyVersion] := by
    rw [same]
    have byte : (x.keyVersion.toBitVec.zeroExtend 64).truncate 8 = x.keyVersion.toBitVec := by
      bv_decide
    simp [ShaReply.argument, storeLE, byte]
  have writes : Changes [(k, 1)] s.mem heap := by
    rw [same]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have effect : GoEffect p writerAssert H sp ([(k, 1)] ++ GoLocals.parts ⟨sp, depth, 344⟩ []) 0
      s.mem heap := own.own (List.mem_singleton_self _) writes
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have away := apart ptr cap buffer
  have one : Clear [(k, 1)] o 40 := .single (away _ (.head _)).flip
  have two : Clear [(k, 1)] ptr cap.toNat := .single (away _ (.tail _ (.head _))).flip
  have seat : Seat writerAssert p H ⟨sp, depth, 344⟩ g I start (lowered 64 area) o fields cost
      msg heap :=
    ⟨h.seat.locals.object (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨own, free⟩) writes, ptr, cap, buffer.after effect one two⟩
  have cell : readLE heap (sp + 88) 8 = o := seat.locals.holds (88, 8, _) (by field_mem)
  have table : readLE heap (sp + 80) 8 = btcdRV64WriterITabBase :=
    seat.locals.holds (80, 8, _) (by field_mem)
  have tab := env.constants (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])
  have text := linked.now seat.locals.frame
  dsimp only at text
  rw [← same]
  rv_window text ex
  simp only [h.stack, arg]
  rw [table, cell, method (tab.now seat.locals.frame)]
  refine ⟨load seat (by decide), entry env, load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl, rfl, rfl,
    .owned (own.after effect.grown), value, fun ptr' cap' other => ?_⟩
  obtain ⟨rfl, rfl⟩ := (buffer.after effect one two).same other
  exact away

/-- The callee stores the position and passes it to binary.Write. -/
private theorem passPosition (h : At (there + 124) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 11 = 0)
    {x : ScriptPathExtension} (some : ext = some x) :
    CheckedArrives p s fun u =>
      At btcdRV64BinaryWriteTrampolineBase
        ((60, 4, x.codeSeparatorPosition.toBitVec.zeroExtend 64) :: fields) cost size msg u ∧
        u.regs 1 = there + 170 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        (u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase) ∧
        u.regs 14 = btcdRV64Uint32TypeBase ∧ u.regs 15 = sp + word 60 := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have frame := h.seat.locals.frame
  have text := linked.now frame
  have ex := linked.1
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 72) 8 = q := h.know (72, 8, _) (by field_mem)
  have pos := field options.object options.aligned 60 4 (by decide) (.inl rfl) rfl
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, object]
  rw [show readLE s.mem (q + 60) 4 = _ from frame.read pos.2, (options.leaf x some).2.2]
  refine ⟨h.get (by decide), pos.1, keep h.seat linked 60 4
    (x := x.codeSeparatorPosition.toBitVec.zeroExtend 64) (of_decide_eq_true rfl) (by decide)
    (by decide) (fun q => ((slot_four _ _ _).trans rfl).trans ?_) fun q0 seat text => ?_⟩
  · bv_decide
  rv_window text ex
  have cell : readLE q0 (sp + 88) 8 = o := seat.locals.holds (88, 8, _) (by field_mem)
  have table : readLE q0 (sp + 80) 8 = btcdRV64WriterITabBase :=
    seat.locals.holds (80, 8, _) (by field_mem)
  simp only [h.stack, cell, table]
  exact ⟨load seat (by decide), load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The callee returns a nil error. -/
private theorem leave {l : Fields} {a : Word} (h : At a (passed o back l) cost size msg s)
    (at_ : a = there + 218 ∨ a = there + 170 ∧ s.regs 10 = 0) (even : back &&& ~~~1 = back)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      u.pc = back ∧ u.regs 2 = sp + 64 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  dsimp only at text ex
  have saved : readLE s.mem sp 8 = back := by
    simpa [word] using h.know (0, 8, _) (by field_mem)
  have base : DataAccess p.readable sp 8 := by
    simpa [word] using h.get (q := word 0) (k := 8) (by decide)
  rcases at_ with rfl | ⟨rfl, none⟩
  · rv_window text ex
    simp only [h.stack, saved]
    exact ⟨base, even, trivial, h.thread, trivial⟩
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, saved]
  exact ⟨base, even, trivial, h.thread, trivial⟩

/-- The callee writes the three fields and reaches its last test. -/
private theorem writes (h : At (there + 54) outer cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = q)
    (table : s.regs 11 = btcdRV64WriterITabBase) (last : s.regs 12 = o) {x : ScriptPathExtension}
    (some : ext = some x) (small : size + 37 ≤ most)
    (room : cost + H.charge 1 + 3 * fee ≤ H.room start)
    (next : ∀ t, At (there + 170) outer (cost + H.charge 1 + 3 * fee) (size + 37)
      (msg ++ x.encode) t → t.regs 10 = 0 → Served p lib post t) : Served p lib post s := by
  have slice := (env.inputs.options.leaf x some).1
  have hash : x.tapleafHash.bytes.length = 32 := by
    rw [← slice.bytes]
    exact List.length_ofFn
  refine .block (passLeaf h env arg table last some) fun t ⟨ht, t1, t10, t11, t12, t13⟩ => ?_
  have frame := ht.seat.locals.frame
  refine ht.append env t1 (by decide) t10 t11 (input := x.tapleafHash.bytes)
    (by rw [t12, hash]; rfl) (by rwa [hash]) ?_ (fun ptr cap buffer r mem j hj => ?_) ?_
    (of_decide_eq_true rfl) (by omega) (by omega) fun t none ht => ?_
  · rw [hash]
    exact .input frame (slice.span.mono fun _ h => h.1) (slice.span.mono fun _ h => h.2)
  · rw [hash] at hj
    exact (buffer.fresh r mem).1.apart _ (slice.span.2 j hj).2
  · rw [hash]
    exact (frame.argument (len := 32) (slice.span.mono fun _ h => h.2)).trans slice.bytes
  rw [hash] at ht
  refine .block (askByte ht env none) fun t ⟨ht, t1, t10⟩ => ?_
  refine ht.make env.texts .one (env.types .one) env.makes env.deep t1 (by decide) t10
    (of_decide_eq_true rfl) (by change cost + fee + H.charge 1 ≤ _; omega)
    fun t k t10 own apart ht => ?_
  refine .block (passVersion ht env t10 own apart some)
    fun t ⟨ht, t1, t10, t11, t12, t13, source, bytes, apart⟩ => ?_
  refine ht.append env t1 (by decide) t10 t11 (input := [x.keyVersion]) t12
    (by rw [t13]; exact Nat.le_refl 1) source apart bytes (of_decide_eq_true rfl)
    (by change size + 32 + 1 ≤ most; omega) (by change cost + fee + H.charge 1 + fee ≤ _; omega)
    fun t none ht => ?_
  refine .block (passPosition ht env none some) fun t ⟨ht, t1, t10, t11, t12, t14, t15⟩ => ?_
  refine ht.number env t1 (by decide) t10 t11 t12 (.inl t14) t15
    (c := x.codeSeparatorPosition) (by simp) (of_decide_eq_true rfl) (by decide)
    (by change size + 32 + 1 + 4 ≤ most; omega)
    (by change cost + fee + H.charge 1 + fee + fee ≤ _; omega) fun t none ht => next t ?_ none
  rw [ScriptPathExtension.encode, ← List.append_assoc, List.append_cons]
  exact ht.relax (fun _ => .tail _) (by change cost + fee + H.charge 1 + fee + fee ≤ _; omega)
    (by change size + 32 + 1 + 4 ≤ _; omega)

/-- The message holds the extension, and the caller continues with a nil error. -/
theorem Stage.extended {sp : Word}
    (h : Stage p H sp g depth I start o (here + 1254) (located link q o v kind i start) cost size
      msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (deep : e + 64 ≤ depth) (small : size + 37 ≤ most)
    (room : cost + H.charge 1 + 3 * fee ≤ H.room start)
    (next : ∀ t, Stage p H sp g depth I start o (here + 1270) (located link q o v kind i start)
      (cost + H.charge 1 + 3 * fee) (size + 37) (msg ++ extPart ext) t → t.regs 10 = 0 →
      Served p lib post t) : Served p lib post s := by
  have frame := h.seat.locals.frame
  have env' : Env p lib H (depth - 64) I start e fee v kind i outs q annex ext most :=
    { env with deep := by omega }
  have back {t : State} {cost size : Nat} {msg : List UInt8} {a : Word}
      (ht : Inner p H (sp - word 64) g (depth - 64) I start o a
        (passed o (here + 1270) (located link q o v kind i start)) cost size msg t)
      (at_ : a = there + 218 ∨ a = there + 170 ∧ t.regs 10 = 0) :
      CheckedArrives p t fun u => Stage p H sp g depth I start o (here + 1270)
        (located link q o v kind i start) cost size msg u ∧ u.regs 10 = 0 := by
    obtain ⟨u, path, pc, stack, thread, none, same⟩ := leave ht at_ (by decide) env'
    refine ⟨u, path, ⟨pc, stack.trans (BitVec.sub_add_cancel _ _), thread, ?_, ht.short⟩, none⟩
    rw [same]
    refine Seat.higher (k := 64) (?_ : Seat writerAssert p H ⟨sp - word 64, depth - 64, 344⟩ g I
      start (lowered 64 area) o (Fields.lowered 64 (located link q o v kind i start)) cost msg
      t.mem) frame (by change 64 ≤ depth; omega)
    exact ht.seat.forget fun f mem => .tail _ (.tail _ (.tail _ mem))
  refine h.flag env (by omega) fun t ht t10 t11 t12 => ?_
  cases some : ext with
  | none =>
    rw [some] at ht
    refine .block (back ht (.inl rfl)) fun u ⟨hu, zero⟩ => next u ?_ zero
    rw [some, extPart, List.append_nil]
    exact hu.relax (fun _ => id) (by omega) (by omega)
  | some x =>
    rw [some] at ht
    refine writes ht env' t10 t11 t12 some small room fun t ht last => ?_
    refine .block (back ht (.inr ⟨rfl, last⟩)) fun u ⟨hu, zero⟩ => next u ?_ zero
    rw [some]
    exact hu

end BtcLean.Impl.ISA.RV64.Taproot
