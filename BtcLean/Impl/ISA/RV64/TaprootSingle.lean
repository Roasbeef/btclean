import BtcLean.Impl.ISA.RV64.TaprootLookup
import BtcLean.Impl.ISA.SegwitModes

/-!
  # The hash of one output in the btcd BIP341 message on RV64

  For SINGLE the function serializes the output at the index of the signed
  input into a second digest. It then appends the hash to the buffer.

  Checked claims:
  * The message is extended by the hash that the reference calls
    sha_single_output, and only for SINGLE.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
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
private theorem passOutput (h : Digest (here + 1446) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Digest btcdRV64WriteTxOutBase fields cost msg input u ∧ u.mem = s.mem ∧
        u.regs 1 = here + 1456 ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = d ∧ u.regs 12 = 0 ∧
        u.regs 13 = 0 ∧ u.regs 14 = s.regs 14 := by
  refine from_pc h.ready.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have stack := h.ready.stack
  have cell : readLE s.mem (sp + 112) 8 = d := h.ready.know (112, 8, _) (by field_mem)
  rv_window text ex
  simp only [stack, cell]
  exact ⟨h.ready.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, stack, h.ready.thread⟩ rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function asks for the hash of the output. -/
private theorem passSum (h : Digest (here + 1456) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      Digest btcdRV64ShaSumTrampolineBase fields cost msg input u ∧ u.regs 1 = here + 1472 ∧
        u.regs 10 = d ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 ∧ u.regs 13 = 0 := by
  refine from_pc h.ready.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have stack := h.ready.stack
  have cell : readLE s.mem (sp + 112) 8 = d := h.ready.know (112, 8, _) (by field_mem)
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [stack, cell]
  exact ⟨h.ready.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, stack, h.ready.thread⟩ rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function passes the hash to the buffer. -/
private theorem passHash (h : At (here + 1472) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteTrampolineBase plain cost size msg u ∧ u.mem = s.mem ∧
        u.regs 1 = here + 1484 ∧ u.regs 10 = o ∧ u.regs 11 = s.regs 10 ∧ u.regs 12 = s.regs 11 ∧
        u.regs 13 = s.regs 12 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The function continues with the extension. -/
private theorem leave (h : At (here + 1484) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 11 = 0) :
    CheckedArrives p s fun u => At (here + 1254) plain cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  rv_window text ex
  simp only [none, BEq.rfl, ↓reduceIte]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl⟩

/-- The digest takes the serialized output. -/
private theorem absorb (h : Digest (here + 1446) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (one : isSingle kind = true) (lt : i < TxRead.count start (v.tx + 32))
    (table : writerAssert.Table p H s.mem (s.regs 10)) (arg : s.regs 14 = outRow start v i)
    (room : cost + fee ≤ H.room start)
    (next : ∀ t, Digest (here + 1456) fields (cost + fee) msg
      (Codec.encode (TxRead.output start (outRow start v i))) t → t.regs 10 = 0 →
      Served p lib post t) : Served p lib post s := by
  refine .block (passOutput h env) fun t ⟨ht, tm, t1, t10, t11, t12, t13, t14⟩ => ?_
  replace t14 := t14.trans arg
  obtain ⟨short, full⟩ := env.inputs.single one lt
  have frame := ht.ready.locals.frame
  have stack := ht.ready.stack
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
      Source p H ⟨sp, e, 40⟩ t.mem b n :=
    (Source.input frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2)).enter frame env.deep
      (by decide : 40 ≤ 280)
  refine (env.wire.output I start [] t (fun _ => id) (fun _ _ => rfl)
    (ht.enter (code := btcdRV64WriteTxOut)
    (env.texts _ (by simp [texts])) env.deep (by decide) t1 (by decide)) (by rwa [t10, tm]) ?_ ?_
    t12 t13 (by rw [t14]; exact align) ?_ ?_ ?_ ?_ ?_ (ht.room room)).bind
    fun u ⟨ret, err, stream, effect⟩ => next u ?_ err
  · rw [stack, t11]
    exact ht.sink.enter frame env.deep (by decide : 40 ≤ 280)
  · rw [t14]
    have : (TxRead.slice t.mem (outRow start v i + 8)).length =
        TxRead.count t.mem (outRow start v i + 8) := List.length_ofFn
    rw [this, lenAt]
    simp only [List.length_nil]
    omega
  · rw [stack, t14]
    exact source record
  · rw [t11, t14]
    exact clear record
  · rw [stack, t14, ptrAt, lenAt]
    exact source lock
  · rw [t11, t14, ptrAt, lenAt]
    exact clear lock
  · rw [t14, capAt, lenAt]
    exact full
  rw [t11, t14, out] at stream
  rw [t11, stack] at effect
  exact ht.step (rs := [(8, 32)]) effect stream (of_decide_eq_true rfl) (by decide) (by decide)
    ⟨ret.1.trans t1, ret.2.1.trans stack, ret.2.2.trans ht.ready.thread⟩

/-- The message takes the hash of the digest. -/
private theorem squeeze (h : Digest (here + 1456) fields cost msg input s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0)
    (short : msg.length ≤ size) (len : input.length < 2 ^ 61) (small : size + 32 ≤ most)
    (room : cost + 2 * fee ≤ H.room start)
    (next : ∀ t, At (here + 1254) plain (cost + 2 * fee) (size + 32)
      (msg ++ Sha256.sha256 input) t → Served p lib post t) : Served p lib post s := by
  refine .block (passSum h env none) fun t ⟨ht, t1, t10, t11, t12, t13⟩ => ?_
  refine ht.hop (hopSum env.texts) fun u hu regs um => ?_
  have stack := hu.ready.stack
  have frame := hu.ready.locals.frame
  have u1 := (regs 1 (by decide)).trans t1
  refine (env.sha.sum I start input u (hu.enter (code := btcdRV64ShaSum)
    (env.texts _ (by simp [texts])) env.deep (by decide) u1 (by decide)) ?_ len
    ⟨(regs 11 (by decide)).trans t11, (regs 12 (by decide)).trans t12,
      (regs 13 (by decide)).trans t13⟩ (hu.room (by omega))).run
    fun x ⟨ret, x11, x12, read, free, live, hash, effect⟩ => ?_
  · rw [stack, regs 10 (by decide), t10]
    exact hu.sink.enter frame env.deep (by decide : 40 ≤ 280)
  rw [stack] at effect
  have hx := hu.slots (rs := [(8, 32)]) (b := here + 1472) effect (of_decide_eq_true rfl)
    (by decide) (by decide) ⟨ret.1.trans u1, ret.2.1.trans stack, ret.2.2.trans hu.ready.thread⟩
  have source : Source p H ⟨sp, depth, 280⟩ x.mem (x.regs 10) 32 :=
    ⟨read, ⟨read.1, fun i hi => GoHeap.fresh_safe frame.used.whole (free i hi) (live i hi)⟩,
      ⟨read.1, fun i hi => frame.used.free_off frame.held (free i hi)⟩⟩
  have clear : Clear (GoBuffer.objects o ptr cap) (x.regs 10) 32 := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (hu.buffer.head.miss free).flip
    exact (hu.buffer.data.miss free).flip
  have buffer := hx.buffer
  refine .block (passHash ((hx.relax (fun _ => .tail _) (Nat.le_refl _)).stage short) env)
    fun y ⟨hy, ym, y1, y10, y11, y12, y13⟩ => ?_
  have size32 : (Sha256.sha256 input).length = 32 := Sha256.sha256_length input
  refine hy.write env y1 (by decide) y10 y11 (input := Sha256.sha256 input)
    (by rw [size32, y12, x11]; rfl) (by rw [size32, y13]; exact x12.1)
    (by rwa [size32, ym])
    (fun ptr' cap' other => ?_) (by rw [size32, ym]; exact hash) (of_decide_eq_true rfl)
    (by omega) (by omega) fun z none hz => ?_
  · rw [ym] at other
    obtain ⟨rfl, rfl⟩ := buffer.same other
    rwa [size32]
  refine .block (leave hz env none) fun t ht => next t ?_
  exact ht.relax (fun _ => id) (by omega) (by omega)

/-- The message holds the hash of the output for SINGLE. -/
theorem Stage.single (h : At (here + 974) plain cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (small : size + 32 ≤ most) (room : cost + H.charge 120 + 4 * fee ≤ H.room start)
    (bad : isSingle kind = true → ¬i < TxRead.count start (v.tx + 32) →
      ∀ t, At (here + 1074) plain cost size msg t → Served p lib post t)
    (next : (isSingle kind = true → i < TxRead.count start (v.tx + 32)) →
      ∀ t, At (here + 1254) plain (cost + H.charge 120 + 4 * fee) (size + 32)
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

end BtcLean.Impl.ISA.RV64.Taproot
