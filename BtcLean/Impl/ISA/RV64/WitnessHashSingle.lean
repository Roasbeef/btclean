import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The double hash of one output in RV64 SignatureHash

  This joins the blocks and calls that hash the output with the same
  index as the signed input.

  Checked claims:
  * The serializer appends the exact wire encoding of the output.
  * The output slot receives the double SHA-256 of that encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

open BtcLean.Serialize
open Core.Bip143 (outputBytes scriptLength scriptData)

variable {p : Permissions} {sp c off back : Word} {m : Memory} {g g' : Nat → Word} {t : State}
  {bytes : List UInt8} {post : State → Prop}

/-- A call to the output serializer appends the encoded output. -/
theorem Stage.output {row data : Word} {out : TxOut} {os : List (Word × Nat)}
    (h : Stage sp m (spots sp os) c g bytes off t) (w : Writer p sp c m (spots sp os))
    (fit : Within os)
    (run : CheckedArrives p t (fun u => Call .output sp g' t.mem (sp + c) back u ∧
      u.regs 11 = readLE t.mem row 8 ∧ u.regs 12 = row + 8#64))
    (rec : OutputRow p sp m row data out) (aligned : row.toNat % 8 = 0)
    (fits : bytes.length + (Codec.encode out).length < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Stage sp m (spots sp os) c g' (bytes ++ Codec.encode out) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have now : OutputRow p sp t.mem row data out := rec.after h.mem fit
  have clear {a : Word} {n : Nat} (f : Foreign p sp a n) := f.2.clear fit
  refine h.toPoint.serve w.env w.own run Changes.refl even
    (fun u call more => ⟨w.receiver call, ?_⟩) (fun u call _ => w.pair call)
    (fun u v call more _ effect pt => ?_)
  · have size := now.decode
    unfold CoreSha.Source
    rw [more.2, call.mem, size.1, size.2, call.obj]
    have script := rec.record.field 8 32 (by decide)
    exact ⟨aligned_add aligned (by decide) (by decide),
      ⟨script.1, clear script (sp + c, 104) w.obj,
        below_gap call (clear script (sp + below.1, below.2) w.low)⟩,
      ⟨rec.payload.1, clear rec.payload (sp + c, 104) w.obj,
        below_gap call (clear rec.payload (sp + below.1, below.2) w.low)⟩⟩
  · have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 10)
        (outputBytes u.mem (u.regs 11) (u.regs 12)) := effect
    rw [more.1, more.2, call.mem, now.encode, call.obj] at grow
    exact next v ⟨pt, grow bytes h.data fits⟩

/-- From the SINGLE block to the join, the output hash slot receives the
double SHA-256 of the output at the signed index. -/
theorem single {tx row data : Word} {i : Nat} {out : TxOut} (env : Env p sp m)
    (h : Point sp m (spots sp pairing) g 1900#64 t)
    (index : g 9 = word i) (body : g 21 = tx) (even : tx.toNat % 8 = 0)
    (rows : readLE m (tx + 24#64) 8 + word (40 * i) = row) (aligned : row.toNat % 8 = 0)
    (header : Foreign p sp (tx + 24#64) 8) (rec : OutputRow p sp m row data out)
    (next : ∀ v, Point sp m (spots sp pairing)
        (put (put (put g 18 (sp + 400#64)) 22 (sp + 368#64)) 23 (sp + 208#64)) 1372#64 v →
      ShaReply.argument v.mem (sp + 240#64) 32#64 = Sha256.sha256d (Codec.encode out) →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have inside : Within pairing := by decide
  have w := env.second inside (by simp [pairing]) (by simp [pairing])
  have buf : (sp + 368#64, 32) ∈ spots sp pairing := by simp [spots, pairing]
  have gap : DisjointRead (sp + 400#64) 104 (sp + 368#64) 32 :=
    DisjointRead.atOffsets sp (by decide)
  have low : DisjointRead (sp + below.1) 4096 (sp + 368#64) 32 :=
    DisjointRead.atOffsets sp (by decide)
  have small : (Codec.encode out).length < 2 ^ 32 := by
    change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
    rw [← Script.Sighash.serializeScriptCode_eq_encode]
    have := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
    have := rec.small
    have : (Codec.encode out.value).length = 8 := rfl
    simp only [List.length_append, Script.Sighash.serializeScriptCode]
    omega
  have temps : Changes (spots sp pairing) t.mem (wipe t.mem sp (context 400#64)) :=
    spots_mono (second_changes t.mem sp) (by simp [pairing])
  refine h.construct w (pairSite h (env.within h.mem inside)) temps (by decide) fun t1 h1 => ?_
  have e1 := env.within h1.mem inside
  have first := (rec.record.head 8 (by decide)).1
  refine h1.output w inside (rowSite h1.toPoint e1 (g := put g 18 (sp + 400#64)) rfl index body
    (by rw [header.keep h1.mem inside]; exact rows) (header.word even (by decide))
    ⟨aligned, first⟩) rec aligned (by simp only [List.length_nil]; omega) (by decide)
    fun t2 h2 => ?_
  have e2 := env.within h2.mem inside
  refine h2.finalize w (pairFinalize h2.toPoint e2 rfl) (buffer_changes _ _)
    (by simp [spots, pairing]) (clearSpot sp 400#64 104 (by decide)) buf gap low
    (by decide) fun t3 h3 d3 => ?_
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
  refine Stage.finalize (rs := spots sp pairing) (m := m)
    ⟨⟨h5.pc, h5.top, h5.kept, h3.mem.trans (sub h5.mem)⟩, h5.data⟩ w
    (pairLast h5.toPoint e5 r5 rfl) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) buf gap low (by decide) fun t6 h6 d6 => ?_
  have e6 := env.within h6.mem inside
  obtain ⟨t7, path, pc, top, kept, mem⟩ := pairCopy h6 e6
  refine .code path (next t7 ⟨pc, top, kept, ?_⟩ ?_)
  · rw [mem]
    exact h6.mem.trans (spots_mono (fetch_changes _ _ _ _) (by simp [pairing]))
  · rw [mem, fetch_copy]
    exact d6

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
