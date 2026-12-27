import BtcLean.Impl.ISA.SegwitModes
import BtcLean.Impl.ISA.X86.TaprootLookup

/-!
  # The hash of one output in the btcd BIP341 message on x86-64

  For SINGLE the function serializes the output at the index of the signed
  input into a second digest. It then appends the hash to the buffer.

  Checked claims:
  * The message is extended by the hash that the reference calls
    sha_single_output, and only for SINGLE.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid output_small)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot (isSingle)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link ptr cap d w : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory}
  {msg input : List UInt8} {s : State} {post : State → Prop} {v : Args} {kind : UInt8}
  {outs : List TxOut} {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Stage p H sp g depth I start o
local notation "Digest" => Nested p H sp g depth I start o ptr cap d
local notation "plain" => located link q o v kind i start
local notation "fields" => (112, 8, d) :: located link q o v kind i start

/-- The function passes the digest and the record to WriteTxOut. -/
private theorem passOutput (h : Digest (Runs (here + 2008) sp g) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Digest (Calls btcdAMD64WriteTxOutBase (here + 2022) sp g) fields cost msg input u ∧
        u.mem = storeLE 8 s.mem (sp - 8) (here + 2022) ∧
        u.regs 0 = s.regs 0 ∧ u.regs 3 = d ∧ u.regs 1 = 0 ∧ u.regs 7 = 0 ∧
        u.regs 6 = s.regs 6 := by
  refine from_pc h.ready.run.pc ?_
  have frame := h.ready.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.ready.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 112) 8 = d := h.ready.know (112, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.ready.get env.user (by decide), below env.user frame env.push, by dsimp only; decide, _,
    .refl, h.asks env.push (enters% run) (by decide), congrArg (storeLE _ _ _) (by decide), rfl,
    rfl, rfl, rfl, rfl⟩

/-- The function asks for the hash of the output. -/
private theorem passSum (h : Digest (Runs (here + 2022) sp g) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Digest (Calls btcdAMD64ShaSumBase (here + 2044) sp g) fields cost msg input u ∧
        u.regs 0 = d ∧ u.regs 3 = 0 ∧ u.regs 1 = 0 ∧ u.regs 7 = 0 := by
  refine from_pc h.ready.run.pc ?_
  have frame := h.ready.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.ready.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 112) 8 = d := h.ready.know (112, 8, _) (by field_mem)
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.ready.get env.user (by decide), below env.user frame env.push, by dsimp only; decide, _,
    .refl, h.asks env.push (enters% run) (by decide), rfl, rfl, rfl, rfl⟩

/-- The function passes the hash to the buffer. -/
private theorem passHash (h : At (Runs (here + 2044) sp g) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64BufferWriteBase (here + 2066) sp g) plain cost size msg u ∧
        u.mem = storeLE 8 s.mem (sp - 8) (here + 2066) ∧ u.regs 0 = o ∧ u.regs 3 = s.regs 0 ∧
        u.regs 1 = s.regs 3 ∧ u.regs 7 = s.regs 1 := by
  refine from_pc h.run.pc ?_
  have frame := h.seat.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.get env.user (by decide), below env.user frame env.push, by dsimp only; decide, _, .refl,
    asks h.seat env.push h.short (enters% run) (by decide), congrArg (storeLE _ _ _) (by decide),
    rfl, rfl, rfl, rfl⟩

/-- The function continues with the extension. -/
private theorem leave (h : At (Runs (here + 2066) sp g) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 3 = 0) :
    CheckedArrives p s fun u => At (Runs (here + 1743) sp g) plain cost size msg u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  x86_block text
  simp only [none, BEq.rfl, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (h.run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩

/-- The digest takes the serialized output. -/
private theorem absorb (h : Digest (Runs (here + 2008) sp g) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (one : isSingle kind = true) (lt : i < TxRead.count start (v.tx + 32))
    (table : writerAssert.Table p H s.mem (s.regs 0)) (arg : s.regs 6 = outRow start v i)
    (room : cost + fee ≤ H.room start)
    (next : ∀ t, Digest (Runs (here + 2022) sp g) fields (cost + fee) msg
      (Codec.encode (TxRead.output start (outRow start v i))) t → t.regs 0 = 0 →
      Served p lib post t) : Served p lib post s := by
  refine .block (passOutput h env) fun t ⟨ht, tm, t0, t3, t1, t7, t6⟩ => ?_
  replace t6 := t6.trans arg
  obtain ⟨short, full⟩ := env.inputs.single one lt
  have frame := ht.ready.locals.frame
  have table : writerAssert.Table p H t.mem (t.regs 0) := by
    have hidden : writerAssert.Table p H t.mem (s.regs 0) := by
      rw [tm]
      exact (pushed h.ready.locals.frame env.push).tables _ table
    rwa [t0]
  have record := env.inputs.tx.output i lt
  have lock := env.inputs.tx.lock i lt
  have align := env.inputs.lined.output i lt
  change Span _ (outRow start v i) 32 at record
  change Span _ (readLE start (outRow start v i + 8) 8)
    (TxRead.count start (outRow start v i + 8)) at lock
  change (outRow start v i).toNat % 8 = 0 at align
  change TxRead.count start (outRow start v i + 8) < 2 ^ 59 at short
  change _ ≤ (readLE start (outRow start v i + 24) 8).toNat ∧
    (readLE start (outRow start v i + 24) 8).toNat < 2 ^ 63 at full
  have out : TxRead.output t.mem (outRow start v i) = TxRead.output start (outRow start v i) :=
    TxRead.output_kept (fun x h => frame.same x h.2) record lock
  have ptrAt : readLE t.mem (outRow start v i + 8) 8 = readLE start (outRow start v i + 8) 8 :=
    frame.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)
  have capAt : readLE t.mem (outRow start v i + 24) 8 = readLE start (outRow start v i + 24) 8 :=
    frame.read ((record.field 24 8 (by decide)).mono fun _ h => h.2)
  have lenAt : TxRead.count t.mem (outRow start v i + 8) =
      TxRead.count start (outRow start v i + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read ((record.field 16 8 (by decide)).mono fun _ h => h.2))
  have clear {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Clear [(d, 120)] b n := .single fun j hj => ht.sink.apart _ (span.2 j hj).2
  have source {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      Source p H ⟨t.regs 4, e, 40⟩ t.mem b n :=
    ht.ready.run.source frame env.deep (by decide)
      (.input frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2))
  refine (env.wire.output I start [] t (fun _ => id) (fun _ _ => rfl)
    (ht.ready.run.enter (code := btcdAMD64WriteTxOut)
    frame (env.texts _ (by simp [texts])) env.deep (by decide)) table ?_ ?_
    t1 t7 (by rw [t6]; exact align) ?_ ?_ ?_ ?_ ?_ (ht.room room)).bind
    fun u ⟨ret, err, stream, effect⟩ => next u ?_ err
  · rw [t3, ht.ready.run.run.stack]
    exact { ht.sink with
      toGoOwned := ht.sink.toGoOwned.callee frame (k := 8) env.deep (by dsimp only; omega) }
  · rw [t6]
    have : (TxRead.slice t.mem (outRow start v i + 8)).length =
        TxRead.count t.mem (outRow start v i + 8) := List.length_ofFn
    rw [this, lenAt]
    simp only [List.length_nil]
    omega
  · rw [t6]
    exact source record
  · rw [t3, t6]
    exact clear record
  · rw [t6, ptrAt, lenAt]
    exact source lock
  · rw [t3, t6, ptrAt, lenAt]
    exact clear lock
  · rw [t6, capAt, lenAt]
    exact full
  rw [t3, t6, out] at stream
  rw [t3] at effect
  exact ht.step (rs := [(0, 32)]) (ht.ready.run.effect (qs := [(d, 120)]) frame env.push effect)
    stream (of_decide_eq_true rfl) (by decide) (by decide) (ht.ready.run.back ret)

/-- The message takes the hash of the digest. -/
private theorem squeeze (h : Digest (Runs (here + 2022) sp g) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0)
    (short : msg.length ≤ size) (len : input.length < 2 ^ 61) (small : size + 32 ≤ most)
    (room : cost + 2 * fee ≤ H.room start)
    (next : ∀ t, At (Runs (here + 1743) sp g) plain (cost + 2 * fee) (size + 32)
      (msg ++ Sha256.sha256 input) t → Served p lib post t) : Served p lib post s := by
  refine .block (passSum h env none) fun t ⟨hu, t0, args⟩ => ?_
  have frame := hu.ready.locals.frame
  refine (env.sha.sum I start input t (hu.ready.run.enter (code := btcdAMD64ShaSum) frame
    (env.texts _ (by simp [texts])) env.deep (by decide)) ?_ len args (hu.room (by omega))).run
    fun x ⟨ret, x3, x1, read, free, live, hash, effect⟩ => ?_
  · rw [t0, hu.ready.run.run.stack]
    exact { hu.sink with
      toGoOwned := hu.sink.toGoOwned.callee frame (k := 8) env.deep (by dsimp only; omega) }
  have hx := hu.slots (rs := [(0, 32)]) (hu.ready.run.effect (qs := []) frame env.push effect)
    (of_decide_eq_true rfl) (by decide) (by decide) (hu.ready.run.back ret)
  have source : Source p H ⟨sp, depth, 272⟩ x.mem (x.regs 0) 32 :=
    ⟨read, ⟨read.1, fun i hi => GoHeap.fresh_safe frame.used.whole (free i hi) (live i hi)⟩,
      ⟨read.1, fun i hi => frame.used.free_off frame.held (free i hi)⟩⟩
  have clear : Clear (GoBuffer.objects o ptr cap) (x.regs 0) 32 := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (hu.buffer.head.miss free).flip
    exact (hu.buffer.data.miss free).flip
  have buffer := hx.buffer
  refine .block (passHash ((hx.relax (fun _ => .tail _) (Nat.le_refl _)).stage short) env)
    fun y ⟨hy, ym, y0, y3, y1, y7⟩ => ?_
  have size32 : (Sha256.sha256 input).length = 32 := Sha256.sha256_length input
  have hidden : GoEffect p writerAssert H sp [] 0 x.mem y.mem := by
    rw [ym]
    exact pushed hx.ready.locals.frame env.push
  have still : ShaReply.argument y.mem (x.regs 0) 32 = ShaReply.argument x.mem (x.regs 0) 32 :=
    hidden.argument source.2.1 fun _ no => by cases no
  refine hy.write env y0 y3 (input := Sha256.sha256 input)
    (by rw [size32, y1, x3]; rfl) (by rw [size32, y7]; exact x1.1)
    (by rw [size32]; exact ⟨source.1, source.2.1.mono fun _ s => s.grown hidden.grown, source.2.2⟩)
    (fun ptr' cap' other => ?_) (by rw [size32]; exact still.trans hash) (of_decide_eq_true rfl)
    (by omega) (by omega) fun z none hz => ?_
  · obtain ⟨rfl, rfl⟩ := (buffer.after hidden (fun _ no => by cases no)
      fun _ no => by cases no).same other
    rwa [size32]
  refine .block (leave hz env none) fun t ht => next t ?_
  exact ht.relax (fun _ => id) (by omega) (by omega)

/-- The message holds the hash of the output for SINGLE. -/
theorem Stage.single (h : At (Runs (here + 1413) sp g) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (small : size + 32 ≤ most) (room : cost + H.charge 120 + 4 * fee ≤ H.room start)
    (bad : isSingle kind = true → ¬i < TxRead.count start (v.tx + 32) →
      ∀ t, At (Runs (here + 1543) sp g) plain cost size msg t → Served p lib post t)
    (next : (isSingle kind = true → i < TxRead.count start (v.tx + 32)) →
      ∀ t, At (Runs (here + 1743) sp g) plain (cost + H.charge 120 + 4 * fee) (size + 32)
      (msg ++ singlePart start v kind i) t → Served p lib post t) : Served p lib post s := by
  have short := h.short
  refine h.nested env (by omega) (fun none t ht => next (by simp [none]) t ?_) bad
    fun one lt t ptr cap d ht => ?_
  · rw [singlePart, ite_eq_right (by simp [none]), List.append_nil]
    exact ht.relax (fun _ => id) (by omega) (by omega)
  refine ht.lookup env lt (by omega) fun t ht table arg => ?_
  refine absorb ht env one lt table arg (by omega) fun t ht none => ?_
  refine squeeze ht env none short ?_ small (by omega) fun t ht => next (fun _ => lt) t ?_
  · exact output_small ((env.inputs.single one lt).1.trans (by decide))
  rw [singlePart, ite_eq_left one]
  exact ht.relax (fun _ => id) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Taproot
