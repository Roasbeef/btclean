import BtcLean.Impl.ISA.X86.TaprootFlag

/-!
  # The BIP342 extension in the btcd BIP341 message on x86-64

  For a script path spend writeDigestExtensions appends the leaf hash, the key
  version and the position of the last executed code separator. It calls the
  buffer's Write through the method table of its io.Writer.

  Checked claims:
  * The message is extended by the encoding of the extension.
  * The caller continues with a nil error and with the words of its frame.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
private theorem method (tab : Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab m) :
    readLE m (btcdAMD64WriterITabBase + 24) 8 = btcdAMD64BufferWriteBase :=
  (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) tab 24 8 (by decide)).trans (by decide +kernel)

/-- The entry can be read. -/
private theorem entry (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    UserSpan p.readable (btcdAMD64WriterITabBase + 24) 8 :=
  env.user.read ((env.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
    (by simp [constants])).1.field 24 8 (by decide))

/-- The callee passes the leaf hash. -/
private theorem passLeaf (h : At (Runs (there + 49) sp g) outer cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = q)
    (table : s.regs 3 = btcdAMD64WriterITabBase) (last : s.regs 1 = o) {x : ScriptPathExtension}
    (some : ext = some x) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64BufferWriteBase (there + 88) sp g) fields cost size msg u ∧
        u.regs 0 = o ∧ u.regs 3 = readLE start (q + 32) 8 ∧ u.regs 1 = 32 ∧
        32 ≤ (u.regs 7).toNat := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  have options := env.inputs.options
  have ptr := field env.user options.object 32 8 (by decide)
  have len := field env.user options.object 40 8 (by decide)
  have cap := field env.user options.object 48 8 (by decide)
  have slice := (options.leaf x some).1
  have total := slice.size
  have enough := slice.room
  rw [BitVec.add_assoc] at total enough
  have tab := env.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants])
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine keep env.user h.seat linked 72 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_
  have later : ∀ f ∈ (72, 8, q) :: (80, 8, btcdAMD64WriterITabBase) :: (64, 8, back) ::
      Fields.lowered 72 (located link q o v kind i start), f ∈ fields := by
    intro f mem
    simp only [passed, List.mem_cons] at mem ⊢
    tauto
  x86_block text
  simp only [zeroAdd, run.stack, last]
  refine keep env.user (seat.forget later) linked 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q1 seat text => ?_
  have last' : ∀ f ∈ (88, 8, o) :: (72, 8, q) :: (64, 8, back) ::
      Fields.lowered 72 (located link q o v kind i start), f ∈ (88, 8, o) :: (72, 8, q) ::
      (80, 8, btcdAMD64WriterITabBase) :: (64, 8, back) ::
      Fields.lowered 72 (located link q o v kind i start) := by
    intro f mem
    simp only [List.mem_cons] at mem ⊢
    tauto
  x86_block text
  simp only [zeroAdd, run.stack, table]
  refine keep env.user (seat.forget last') linked 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_
  have frame := seat.locals.frame
  x86_block text
  simp only [zeroAdd, run.stack, arg, table, last]
  rw [show readLE q2 (q + 32) 8 = _ from frame.read ptr.2,
    show readLE q2 (q + 40) 8 = _ from frame.read len.2,
    show readLE q2 (q + 48) 8 = _ from frame.read cap.2, method (tab.now frame)]
  have seat := seat.forget (l' := fields) fun f mem => by
    simp only [passed, List.mem_cons] at mem ⊢
    tauto
  exact ⟨entry env, ptr.1, len.1, cap.1, below env.user frame env.push, by dsimp only; decide, _,
    .refl, asks seat env.push h.short ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), rfl, rfl, total, enough⟩

/-- The callee asks for one byte. -/
private theorem askByte (h : At (Runs (there + 88) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 3 = 0) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64NewObjectBase (there + 117) sp g) fields cost size msg u ∧
        u.regs 0 = GoType.one.base := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [run.stack]
  exact ⟨below env.user h.seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks h.seat env.push h.short (enters% run) (by decide), by change there + _ = _; decide⟩

/-- The callee stores the key version in the new byte and passes it. -/
private theorem passVersion {k : Word} (h : At (Runs (there + 117) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = k)
    (own : GoLocals.Fresh p H ⟨sp, depth, 344⟩ I start s.mem [(k, 1)])
    (apart : ∀ ptr cap, GoBuffer p H ⟨sp, depth, 344⟩ I start o ptr cap msg s.mem →
      Clear (GoBuffer.objects o ptr cap) k 1) {x : ScriptPathExtension} (some : ext = some x) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64BufferWriteBase (there + 158) sp g) fields cost size msg u ∧
        u.regs 0 = o ∧ u.regs 3 = k ∧ u.regs 1 = 1 ∧ u.regs 7 = 1 ∧
        Source p H ⟨sp, depth, 344⟩ u.mem k 1 ∧ ShaReply.argument u.mem k 1 = [x.keyVersion] ∧
        ∀ ptr cap, GoBuffer p H ⟨sp, depth, 344⟩ I start o ptr cap msg u.mem →
          Clear (GoBuffer.objects o ptr cap) k 1 := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have frame := h.seat.locals.frame
  have text := linked.now frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 72) 8 = q := h.know (72, 8, _) (by field_mem)
  have bytes := options.object.field 56 1 (by decide)
  have key : readLE s.mem (q + 56) 1 = x.keyVersion.toBitVec.zeroExtend 64 := by
    rw [show readLE s.mem (q + 56) 1 = _ from frame.read (bytes.mono fun _ h => h.2),
      ← (options.leaf x some).2.1]
    simp [readLE]
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, object, key, arg]
  refine ⟨h.get env.user (by decide), env.user.read (bytes.mono fun _ h => h.1),
    env.user.write own.write, ?_⟩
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
  have seat : Seat writerAssert p H ⟨sp, depth, 344⟩ g I start (lowered 72 area) o fields cost
      msg heap :=
    ⟨h.seat.locals.object (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨own, free⟩) writes, ptr, cap, buffer.after effect one two⟩
  have cell : readLE heap (sp + 88) 8 = o := seat.locals.holds (88, 8, _) (by field_mem)
  have table : readLE heap (sp + 80) 8 = btcdAMD64WriterITabBase :=
    seat.locals.holds (80, 8, _) (by field_mem)
  have tab := env.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants])
  have frame := seat.locals.frame
  have text := linked.now frame
  dsimp only at text
  rw [← same]
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  rw [table, cell, method (tab.now frame)]
  have source : Source p H ⟨sp, depth, 344⟩ heap k 1 := .owned (own.after effect.grown)
  have hidden := pushed (ret := there + 158) frame env.push
  refine ⟨load env.user seat (by decide), entry env, load env.user seat (by decide),
    below env.user frame env.push, by dsimp only; decide, _, .refl,
    asks seat env.push h.short ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), rfl, rfl, rfl, rfl, ?_⟩
  change Source p H _ (storeLE 8 heap (sp - 8) (there + 158)) k 1 ∧
    ShaReply.argument (storeLE 8 heap (sp - 8) (there + 158)) k 1 = _ ∧ _
  refine ⟨⟨source.1, source.2.1.mono fun _ s => s.grown hidden.grown, source.2.2⟩,
    (hidden.argument (len := 1) source.2.1 fun _ no => by cases no).trans value,
    fun ptr' cap' other => ?_⟩
  obtain ⟨rfl, rfl⟩ := ((buffer.after effect one two).after hidden (fun _ no => by cases no)
    fun _ no => by cases no).same other
  exact away

/-- The callee stores the position and passes it to binary.Write. -/
private theorem passPosition (h : At (Runs (there + 158) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 3 = 0)
    {x : ScriptPathExtension} (some : ext = some x) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64BinaryWriteBase (there + 218) sp g)
        ((52, 4, x.codeSeparatorPosition.toBitVec.zeroExtend 64) :: fields) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        (u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase) ∧
        u.regs 6 = btcdAMD64Uint32TypeBase ∧ u.regs 8 = sp + word 52 := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have frame := h.seat.locals.frame
  have text := linked.now frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 72) 8 = q := h.know (72, 8, _) (by field_mem)
  have pos := field env.user options.object 60 4 (by decide)
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, object]
  rw [show readLE s.mem (q + 60) 4 = _ from frame.read pos.2, (options.leaf x some).2.2]
  refine ⟨h.get env.user (by decide), pos.1, keep env.user h.seat linked 52 4
    (x := x.codeSeparatorPosition.toBitVec.zeroExtend 64) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans ?_) fun q0 seat text => ?_⟩
  · bv_decide
  x86_block text
  have cell : readLE q0 (sp + 88) 8 = o := seat.locals.holds (88, 8, _) (by field_mem)
  have table : readLE q0 (sp + 80) 8 = btcdAMD64WriterITabBase :=
    seat.locals.holds (80, 8, _) (by field_mem)
  simp only [zeroAdd, run.stack, cell, table]
  exact ⟨load env.user seat (by decide), load env.user seat (by decide),
    below env.user seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks seat env.push h.short (enters% run) (by decide), rfl, rfl,
    ⟨by change there + _ = _; decide, by change there + _ = _; decide⟩,
    by change there + _ = _; decide, rfl⟩

/-- The callee returns a nil error. -/
private theorem leave {l : Fields} {a : Word}
    (h : At (Runs a sp g) (passed o back l) cost size msg s)
    (at_ : a = there + 263 ∨ a = there + 218 ∧ s.regs 0 = 0) (canonical : back.toNat < 2 ^ 47)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Runs back (sp + 72) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  have saved : readLE s.mem (sp + 64) 8 = back := h.know (64, 8, _) (by field_mem)
  rcases at_ with rfl | ⟨rfl, none⟩
  · x86_block text
    simp only [run.stack]
    exact ⟨h.get env.user (q := 56) (by decide), h.get env.user (q := 64) (by decide),
      by erw [saved]; exact canonical, ⟨saved, rfl, run.thread, run.low, run.high⟩⟩
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get env.user (q := 56) (by decide), h.get env.user (q := 64) (by decide),
    by erw [saved]; exact canonical, ⟨saved, rfl, run.thread, run.low, run.high⟩⟩

/-- The callee writes the three fields and reaches its last test. -/
private theorem writes (h : At (Runs (there + 49) sp g) outer cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = q)
    (table : s.regs 3 = btcdAMD64WriterITabBase) (last : s.regs 1 = o) {x : ScriptPathExtension}
    (some : ext = some x) (small : size + 37 ≤ most)
    (room : cost + H.charge 1 + 3 * fee ≤ H.room start)
    (next : ∀ t, At (Runs (there + 218) sp g) outer (cost + H.charge 1 + 3 * fee) (size + 37)
      (msg ++ x.encode) t → t.regs 0 = 0 → Served p lib post t) : Served p lib post s := by
  have slice := (env.inputs.options.leaf x some).1
  have hash : x.tapleafHash.bytes.length = 32 := by
    rw [← slice.bytes]
    exact List.length_ofFn
  refine .block (passLeaf h env arg table last some) fun t ⟨ht, t0, t3, t1, t7⟩ => ?_
  have frame := ht.seat.locals.frame
  refine ht.write env t0 t3 (input := x.tapleafHash.bytes)
    (by rw [t1, hash]; rfl) (by rwa [hash]) ?_ (fun ptr cap buffer r mem j hj => ?_) ?_
    (of_decide_eq_true rfl) (by omega) (by omega) fun t none ht => ?_
  · rw [hash]
    exact .input frame (slice.span.mono fun _ h => h.1) (slice.span.mono fun _ h => h.2)
  · rw [hash] at hj
    exact (buffer.fresh r mem).1.apart _ (slice.span.2 j hj).2
  · rw [hash]
    exact (frame.argument (len := 32) (slice.span.mono fun _ h => h.2)).trans slice.bytes
  rw [hash] at ht
  refine .block (askByte ht env none) fun t ⟨ht, t0⟩ => ?_
  refine ht.make env.texts .one (env.types .one) env.makes env.deep t0
    (of_decide_eq_true rfl) (by change cost + fee + H.charge 1 ≤ _; omega)
    fun t k t0 own apart ht => ?_
  refine .block (passVersion ht env t0 own apart some)
    fun t ⟨ht, t0, t3, t1, t7, source, bytes, apart⟩ => ?_
  refine ht.write env t0 t3 (input := [x.keyVersion]) t1
    (by rw [t7]; exact Nat.le_refl 1) source apart bytes (of_decide_eq_true rfl)
    (by change size + 32 + 1 ≤ most; omega) (by change cost + fee + H.charge 1 + fee ≤ _; omega)
    fun t none ht => ?_
  refine .block (passPosition ht env none some) fun t ⟨ht, t0, t3, t1, t6, t8⟩ => ?_
  refine ht.number env t0 t3 t1 (.inl t6) t8
    (c := x.codeSeparatorPosition) (by simp) (of_decide_eq_true rfl) (by decide)
    (by change size + 32 + 1 + 4 ≤ most; omega)
    (by change cost + fee + H.charge 1 + fee + fee ≤ _; omega) fun t none ht => next t ?_ none
  rw [ScriptPathExtension.encode, ← List.append_assoc, List.append_cons]
  exact ht.relax (fun _ => .tail _) (by change cost + fee + H.charge 1 + fee + fee ≤ _; omega)
    (by change size + 32 + 1 + 4 ≤ _; omega)

/-- The message holds the extension, and the caller continues with a nil error. -/
theorem Stage.extended {sp : Word}
    (h : Stage p H sp g depth I start o (Runs (here + 1743) sp g) (located link q o v kind i start)
      cost size msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (deep : e + 80 ≤ depth) (small : size + 37 ≤ most)
    (room : cost + H.charge 1 + 3 * fee ≤ H.room start)
    (next : ∀ t, Stage p H sp g depth I start o (Runs (here + 1768) sp g)
      (located link q o v kind i start) (cost + H.charge 1 + 3 * fee) (size + 37)
        (msg ++ extPart ext) t → t.regs 0 = 0 →
      Served p lib post t) : Served p lib post s := by
  have frame := h.seat.locals.frame
  have env' : Env p lib H (depth - 72) I start e fee v kind i outs q annex ext most :=
    { env with deep := by omega }
  have back {t : State} {cost size : Nat} {msg : List UInt8} {a : Word}
      (ht : Inner p H (sp - word 72) g (depth - 72) I start o (Runs a (sp - word 72) g)
        (passed o (here + 1768) (located link q o v kind i start)) cost size msg t)
      (at_ : a = there + 263 ∨ a = there + 218 ∧ t.regs 0 = 0) :
      CheckedArrives p t fun u => Stage p H sp g depth I start o (Runs (here + 1768) sp g)
        (located link q o v kind i start) cost size msg u ∧ u.regs 0 = 0 := by
    obtain ⟨canonical, u, path, run, none, same⟩ := leave ht at_ (by decide) env'
    rw [show sp - word 72 + 72 = sp from BitVec.sub_add_cancel _ _] at run
    refine ⟨canonical, u, path, ⟨run, ?_, ht.short⟩, none⟩
    rw [same]
    refine Seat.higher (k := 72) (?_ : Seat writerAssert p H ⟨sp - word 72, depth - 72, 344⟩ g I
      start (lowered 72 area) o (Fields.lowered 72 (located link q o v kind i start)) cost msg
      t.mem) frame (by change 72 ≤ depth; omega)
    exact ht.seat.forget fun f mem => .tail _ (.tail _ (.tail _ mem))
  refine h.flag env (by omega) fun t ht t0 t3 t1 => ?_
  cases some : ext with
  | none =>
    rw [some] at ht
    refine .block (back ht (.inl rfl)) fun u ⟨hu, zero⟩ => next u ?_ zero
    rw [some, extPart, List.append_nil]
    exact hu.relax (fun _ => id) (by omega) (by omega)
  | some x =>
    rw [some] at ht
    refine writes ht env' t0 t3 t1 some small room fun t ht last => ?_
    refine .block (back ht (.inr ⟨rfl, last⟩)) fun u ⟨hu, zero⟩ => next u ?_ zero
    rw [some]
    exact hu

end BtcLean.Impl.ISA.X86.Taproot
