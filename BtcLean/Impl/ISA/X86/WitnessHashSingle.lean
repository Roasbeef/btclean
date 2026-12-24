import BtcLean.Impl.ISA.X86.WitnessHashFinish
import BtcLean.Impl.ISA.X86.WitnessHashSelect
import BtcLean.Impl.ISA.X86.RepStosq
import BtcLean.Transaction.TxOut

/-!
  # The SINGLE output hash in x86-64 SignatureHash

  For SINGLE with a matching output the routine hashes that output in a
  second context. It clears the context, runs the constructor and calls
  the output serializer. The double hash goes through a local buffer
  into the slot for the output hash.

  Checked claims:
  * The serializer appends the exact wire encoding of the output.
  * The slot receives the double SHA-256 of that encoding.
  * Only the second context, its buffer, the slot and the stack below
    the frame change.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open CoreSha (Service library outputBytes scriptLength scriptData)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs ctx off back src obj : Word} {m tmp : Memory}
  {rs : List (Word × Nat)} {g g' : Nat → Word} {t : State} {bytes : List UInt8}
  {post : State → Prop}

/-- One output record of the caller's transaction. The script object
follows the amount and has the inline or the external form. -/
structure OutputRow (p : Permissions) (sp : Word) (m : Memory) (row data : Word) (out : TxOut) :
    Prop where
  /-- The record is a caller range. -/
  record : Foreign p sp row 40
  /-- It starts with the amount. -/
  value : readLE m row 8 = out.value.toBitVec
  /-- The script object has the inline or the external form. -/
  form : readLE m (row + 36#64) 4 = word out.scriptPubKey.code.val.length ∧
      out.scriptPubKey.code.val.length ≤ 28 ∧ row + 8#64 = data ∨
    readLE m (row + 36#64) 4 = word (out.scriptPubKey.code.val.length + 29) ∧
      readLE m (row + 8#64) 8 = data
  /-- The script length fits the object. -/
  small : out.scriptPubKey.code.val.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign p sp data out.scriptPubKey.code.val.length
  /-- They are the script. -/
  script : ShaReply.argument m data (word out.scriptPubKey.code.val.length) =
    out.scriptPubKey.code.val

/-- A caller range survives every write in the block. -/
theorem Foreign.keep {os : List (Word × Nat)} {heap : Memory} {a : Word} {n : Nat}
    (h : Foreign p sp a n) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    readLE heap a n = readLE m a n :=
  keep.read (h.2.clear fit)

/-- The record survives every write in the block. -/
theorem OutputRow.after {os : List (Word × Nat)} {heap : Memory} {row data : Word} {out : TxOut}
    (h : OutputRow p sp m row data out) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    OutputRow p sp heap row data out := by
  have size := h.record.field 36 4 (by decide)
  have lead := h.record.field 8 8 (by decide)
  have first := h.record.head 8 (by decide)
  have len : (word out.scriptPubKey.code.val.length).toNat = out.scriptPubKey.code.val.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h.record, (first.keep keep fit).trans h.value, ?_, h.small, h.payload, ?_⟩
  · rw [size.keep keep fit, lead.keep keep fit]
    exact h.form
  · refine (keep.argument ?_).trans h.script
    rw [len]
    exact h.payload.2.clear fit

/-- The prevector header gives the length and first byte of the script. -/
theorem OutputRow.decode {row data : Word} {out : TxOut} (h : OutputRow p sp m row data out) :
    scriptLength m (row + 8#64) = out.scriptPubKey.code.val.length ∧
      scriptData m (row + 8#64) = data := by
  have small := h.small
  have len (n : Nat) (lt : n < 2 ^ 32) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have at_ : row + 8#64 + 28 = row + 36#64 := by rw [BitVec.add_assoc]; rfl
  unfold scriptLength scriptData
  rw [at_]
  rcases h.form with ⟨size, inline, eq⟩ | ⟨size, ptr⟩
  · rw [size, len _ (by omega)]
    simp only [inline, ↓reduceIte, eq, and_self]
  · rw [size, len _ (by omega)]
    simp only [show ¬out.scriptPubKey.code.val.length + 29 ≤ 28 by omega, ↓reduceIte, ptr]
    exact ⟨by omega, trivial⟩

/-- The serializer's bytes are the wire encoding of the output. -/
theorem OutputRow.encode {row data : Word} {out : TxOut} (h : OutputRow p sp m row data out) :
    outputBytes m (readLE m row 8) (row + 8#64) = Codec.encode out := by
  obtain ⟨len, ptr⟩ := h.decode
  unfold outputBytes
  rw [len, ptr, h.script, h.value]
  change _ = Codec.encode out.value ++ Codec.encode out.scriptPubKey
  rw [List.append_assoc]
  congr 1
  exact Script.Sighash.serializeScriptCode_eq_encode out.scriptPubKey

/-- The ranges changed while one output is hashed. -/
def pairing : List (Word × Nat) := [below, (240#64, 32), (368#64, 32), (400#64, 104)]

/-- RBP addresses the second context and R12 its digest buffer. -/
def paired (g : Nat → Word) (sp : Word) : Nat → Word := fun j =>
  if j = 5 then sp + 400#64 else if j = 12 then sp + 368#64 else g j

/-- The writer facts for the second context. -/
theorem Env.second {os : List (Word × Nat)} (env : Env p sp m) (fit : Within os)
    (lo : below ∈ os) (obj : (400#64, 104) ∈ os) : Writer p sp (sp + 400#64) m (spots sp os) := by
  refine ⟨env, ?_, List.mem_map.mpr ⟨_, lo, rfl⟩, List.mem_map.mpr ⟨_, obj, rfl⟩,
    env.load 400#64 104 (by decide), env.store 400#64 104 (by decide),
    DisjointRead.atOffsets sp (by decide)⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 (fit q inside)

private theorem constructUser : coreAMD64Sha256CtorBase.toNat < 2 ^ 47 := by decide

private theorem outputUser : coreAMD64OutputWriterBase.toNat < 2 ^ 47 := by decide

private theorem finalizeUser : coreAMD64Sha256FinalizeBase.toNat < 2 ^ 47 := by decide

private theorem resetUser : coreAMD64Sha256ResetBase.toNat < 2 ^ 47 := by decide

/-- The second context is cleared and passed to its constructor. -/
theorem pairSite (h : Point sp fs m rs g 2254#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => Call .construct sp fs (paired g sp)
      (repeatWord t.mem (sp + 400#64) 13 0) (sp + 400#64) 2296#64 u ∧ True) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have room := env.store 400#64 104 (by decide)
  x86_block code
  have c13 : BitVec.zeroExtend 64 (BitVec.truncate 32 (13 : Word)) = 13 := by decide
  have c0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) = 0 := by decide
  simp only [top, zeroAdd, c13, c0]
  rw [ite_eq_left]
  rotate_left
  · exact ⟨df, room.1⟩
  refine ⟨room, ?_⟩
  dsimp only
  have next : Mapped here coreAMD64SignatureHash (repeatWord mem (sp + 400#64) 13 0) := by
    have apart := codeAway room ex
    intro i hi
    exact (repeatWord_outside (apart _ hi)).trans (code _ hi)
  x86_block next
  simp only [top, zeroAdd]
  exact ⟨env.push, constructUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rfl,
    saved_all.mpr ⟨k3, rfl, rfl, k13, k14, k15⟩⟩⟩

/-- The address computed from the index is that of its output record. -/
private theorem scale (a : Word) (i : Nat) :
    a + ((word i + (word i <<< 2 + 0)) <<< 3 + 0) = a + word (40 * i) ∧
    a + ((word i + (word i <<< 2 + 0)) <<< 3 + 8) = a + word (40 * i) + 8#64 := by
  have : word (40 * i) = 40#64 * word i := BitVec.ofNat_mul ..
  rw [this]
  generalize word i = x
  constructor <;> bv_decide

/-- The serializer gets the amount and the script object of the output. -/
theorem rowSite {tx row : Word} {i : Nat} (h : Point sp fs m rs g 2296#64 t)
    (env : Env p sp t.mem) (ctx : g 5 = obj) (index : g 14 = word i) (body : g 15 = tx)
    (rows : readLE t.mem (tx + 24#64) 8 + word (40 * i) = row)
    (header : UserSpan p.readable (tx + 24#64) 8) (first : UserSpan p.readable row 8) :
    CheckedArrives p t (fun u => Call .output sp fs g t.mem obj 2323#64 u ∧
      u.regs 6 = readLE t.mem row 8 ∧ u.regs 2 = row + 8#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r14 : r 14 = word i := k14.trans index
  have r15 : r 15 = tx := k15.trans body
  x86_block code
  replace rows : readLE mem (tx + 24) 8 + word (40 * i) = row := rows
  simp only [top, r14, r15, zeroAdd, scale, rows]
  exact ⟨header, first, env.push, outputUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- The digest buffer is cleared and passed to Finalize. -/
theorem pairFinalize (h : Point sp fs m rs g 2323#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = obj) (buf : g 12 = sp + 368#64) :
    CheckedArrives p t (fun u => Call .finalize sp fs g (cleared t.mem (sp + 368#64)) obj
      2354#64 u ∧ u.regs 6 = sp + 368#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have write := env.store 368#64 32 (by decide)
  have safe := codeAway write ex
  have low : DisjointRead (sp + 368#64) 8 here coreAMD64SignatureHash.size :=
    fun j hj => (by decide : 8 ≤ 32).trans (safe j hj)
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨env.store 368#64 16 (by decide), env.vector 368#64 (by decide), ?_⟩
  have a := (code.afterStore 8 0 low).afterStore 8 0 (safe.storeField 8 8 (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a
  x86_block a
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 384#64 16 (by decide), env.vector 384#64 (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 16 8 (by decide))).afterStore 8 0
    (safe.storeField 24 8 (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at b
  x86_block b
  simp only [top, BitVec.reduceAdd]
  refine ⟨env.push, finalizeUser, _, .refl, ⟨rfl, rfl, ?_, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, k12.trans buf⟩
  simp only [cleared, BitVec.add_assoc]
  rfl

/-- The second context is reset. -/
theorem pairReset (h : Point sp fs m rs g 2354#64 t) (env : Env p sp t.mem) (ctx : g 5 = obj) :
    CheckedArrives p t (fun u => Call .reset sp fs g t.mem obj 2362#64 u ∧ True) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, resetUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩⟩

/-- The first digest is written back into the second context. -/
theorem pairDigest (h : Point sp fs m rs g 2362#64 t) (env : Env p sp t.mem)
    (rax : t.regs 0 = obj) (buf : g 12 = src) :
    CheckedArrives p t (fun u => Call .write sp fs g t.mem obj 2378#64 u ∧
      u.regs 6 = src ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rax,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, k12.trans buf, rfl⟩

/-- The second Finalize overwrites the digest buffer. -/
theorem pairLast (h : Point sp fs m rs g 2378#64 t) (env : Env p sp t.mem)
    (rax : t.regs 0 = obj) (buf : g 12 = src) :
    CheckedArrives p t (fun u => Call .finalize sp fs g t.mem obj 2389#64 u ∧
      u.regs 6 = src) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, finalizeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rax,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, k12.trans buf⟩

/-- The digest is copied into the slot for the output hash, and the path
joins the others at the main constructor. -/
theorem pairCopy (h : Point sp fs m rs g 2389#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => u.pc = here + 1493#64 ∧ u.regs 4 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ u.fsBase = fs ∧
      u.mem = fetch t.mem (sp + 240#64) (sp + 368#64)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have at_ := fun o fit {heap} => hash_code (heap := heap) env o fit
  x86_block code
  have a1 : BitVec.toNat (sp + 368) % 16 = 0 := env.vector 368#64 (by decide)
  have a2 : BitVec.toNat (sp + 384) % 16 = 0 := env.vector 384#64 (by decide)
  simp only [top, zeroAdd, BitVec.reduceAdd, a1, ↓reduceIte, true_and]
  refine ⟨env.load 368#64 16 (by decide), ?_⟩
  simp (disch := decide) only [put_apply, ite_eq_right, top, a2, ↓reduceIte, true_and,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨env.load 384#64 16 (by decide),
    env.store 240#64 16 (by decide), env.vector 240#64 (by decide), ?_⟩
  have c0 := at_ 248#64 (by decide) (at_ 240#64 (by decide) code (readLE mem (sp + 368#64) 8))
    (readLE mem (sp + 376#64) 8)
  x86_block c0
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨env.store 256#64 16 (by decide), env.vector 256#64 (by decide), ?_⟩
  have c1 := at_ 264#64 (by decide) (at_ 256#64 (by decide) c0 (readLE mem (sp + 384#64) 8))
    (readLE mem (sp + 392#64) 8)
  x86_block c1
  refine ⟨by dsimp only; decide, _, .refl, rfl, top,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, rfl, ?_⟩
  simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]

/-- A call to the output serializer appends the encoded output. -/
theorem Stage.output {row data : Word} {out : TxOut} {os : List (Word × Nat)}
    (h : Stage sp fs m (spots sp os) ctx g bytes off t) (w : Writer p sp ctx m (spots sp os))
    (fit : Within os)
    (run : CheckedArrives p t (fun u => Call .output sp fs g' t.mem ctx back u ∧
      u.regs 6 = readLE t.mem row 8 ∧ u.regs 2 = row + 8#64))
    (rec : OutputRow p sp m row data out)
    (fits : bytes.length + (Codec.encode out).length < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage sp fs m (spots sp os) ctx g' (bytes ++ Codec.encode out) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have entry {u : State} (call : Call .output sp fs g' t.mem ctx back u) :
      OutputRow p sp u.mem row data out :=
    rec.after (h.mem.trans (call.mem ▸ linkIn sp _ t.mem w.low)) fit
  have clear {a : Word} {n : Nat} (f : Foreign p sp a n) := f.2.clear fit
  refine h.toPoint.serve w.env w.own w.low run Changes.refl w.usable user
    (fun u call more => ?_) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more _ effect pt => ?_)
  · have size := (entry call).decode
    change CoreSha.Source p u (u.regs 2) 32 ∧
      CoreSha.Source p u (scriptData u.mem (u.regs 2)) (scriptLength u.mem (u.regs 2))
    rw [more.2, size.1, size.2]
    have script := rec.record.field 8 32 (by decide)
    unfold CoreSha.Source
    rw [call.obj]
    exact ⟨⟨script.1, clear script (ctx, 104) w.obj,
        below_gap call (clear script (sp + below.1, below.2) w.low)⟩,
      ⟨rec.payload.1, clear rec.payload (ctx, 104) w.obj,
        below_gap call (clear rec.payload (sp + below.1, below.2) w.low)⟩⟩
  · have grow : CoreSha.Absorbed u v (outputBytes u.mem (u.regs 6) (u.regs 2)) := effect
    have same : readLE t.mem row 8 = readLE u.mem row 8 :=
      ((rec.record.head 8 (by decide)).keep h.mem fit).trans
        (rec.value.trans (entry call).value.symm)
    rw [more.1, more.2, same, (entry call).encode] at grow
    have := grow bytes (entry_data h w call (ts := []) Changes.refl (by simp [Clear])) fits
    rw [call.obj] at this
    exact next v ⟨pt, this⟩

/-- From the SINGLE block to the join, the output hash slot receives the
double SHA-256 of the output at the signed index. -/
theorem single {tx row data : Word} {i : Nat} {out : TxOut} (env : Env p sp m)
    (h : Point sp fs m (spots sp pairing) g 2254#64 t)
    (index : g 14 = word i) (body : g 15 = tx)
    (rows : readLE m (tx + 24#64) 8 + word (40 * i) = row)
    (header : Foreign p sp (tx + 24#64) 8) (rec : OutputRow p sp m row data out)
    (next : ∀ v, Point sp fs m (spots sp pairing) (paired g sp) 1493#64 v →
      ShaReply.argument v.mem (sp + 240#64) 32#64 = Sha256.sha256d (Codec.encode out) →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have inside : Within pairing := by decide
  have w := env.second inside (by simp [pairing]) (by simp [pairing])
  have buf : (sp + 368#64, 32) ∈ spots sp pairing := by simp [spots, pairing]
  have gap : DisjointRead (sp + 400#64) 104 (sp + 368#64) 32 :=
    DisjointRead.atOffsets sp (by decide)
  have low : DisjointRead (sp + below.1) 4104 (sp + 368#64) 32 :=
    DisjointRead.atOffsets sp (by decide)
  have small : (Codec.encode out).length < 2 ^ 32 := by
    change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
    rw [← Script.Sighash.serializeScriptCode_eq_encode]
    have := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
    have := rec.small
    have : (Codec.encode out.value).length = 8 := rfl
    simp only [List.length_append, Script.Sighash.serializeScriptCode]
    omega
  refine h.construct w (pairSite h (env.within h.mem inside)) ?_ (by decide) fun t1 h1 => ?_
  · refine fun x gap => repeatWord_outside (gap (sp + 400#64, 104) (by simp [spots, pairing]))
  have e1 := env.within h1.mem inside
  refine h1.output w inside (rowSite h1.toPoint e1 (g := paired g sp) rfl index body
    (by rw [header.keep h1.mem inside]; exact rows) header.1 (rec.record.head 8 (by decide)).1)
    rec (by simp only [List.length_nil]; omega) (by decide) fun t2 h2 => ?_
  have e2 := env.within h2.mem inside
  refine h2.finalize w (pairFinalize h2.toPoint e2 rfl rfl) (cleared_changes _ _)
    (by simpa using buf) (Clear.single gap.flip) buf gap low (by decide) fun t3 h3 d3 => ?_
  have e3 := env.within h3.mem inside
  let os : List (Word × Nat) := [below, (400#64, 104)]
  have sub {a b : Memory} (c : Changes (spots sp os) a b) : Changes (spots sp pairing) a b :=
    spots_mono c (by simp [os, pairing])
  have clear : Clear (spots sp os) (sp + 368#64) 32 := clearSpot sp _ _ (by decide)
  refine Point.reset (h3.rebase (spots sp os)) (e3.second (by decide) (by simp [os]) (by simp [os]))
    (pairReset h3 e3 rfl) (by decide) fun t4 h4 r4 => ?_
  have e4 := e3.within h4.mem (by decide)
  refine h4.write (e3.second (by decide) (by simp [os]) (by simp [os]))
    (pairDigest h4.toPoint e4 r4 rfl) Changes.refl (ts := []) (by simp) (by simp [Clear])
    ((h4.mem.argument clear).trans d3) (env.load 368#64 32 (by decide)) gap low
    ?_ (by decide) fun t5 h5 r5 => ?_
  · simp [Sha256.sha256_length]
  have e5 := e3.within h5.mem (by decide)
  have h5' : Stage sp fs m (spots sp pairing) (sp + 400#64) (paired g sp)
      ([] ++ Sha256.sha256 ([] ++ Codec.encode out)) 2378#64 t5 :=
    ⟨⟨h5.pc, h5.top, h5.kept, h5.tls, h5.direction, h3.mem.trans (sub h5.mem)⟩, h5.data⟩
  refine h5'.finalize w (pairLast h5.toPoint e5 r5 rfl) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) buf gap low (by decide) fun t6 h6 d6 => ?_
  have e6 := env.within h6.mem inside
  obtain ⟨_, t7, path, pc, top, kept, tls, mem⟩ := pairCopy h6 e6
  refine .code path (next t7 ⟨pc, top, kept, tls, path.direction.trans h6.direction, ?_⟩ ?_)
  · rw [mem]
    exact h6.mem.trans ((put32_changes _ _ _ _ _ _).mono (by simp [spots, pairing]))
  · rw [mem, fetch, put32_copy]
    exact d6

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
