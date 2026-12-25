import BtcLean.Impl.ISA.X86.SchnorrHashSingle

/-!
  # Filling the output cache in x86-64 SignatureHashSchnorr

  When the execution data has no hash for the signed output, the routine
  hashes that output in a second context and stores the digest and a flag
  there.

  Checked claims:
  * The execution data then holds the hash of the encoded output.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Core.Bip143 (OutputRow put32_copy put32_changes)
open Eval.WitnessHash (below saved cleared cleared_changes)
open Hasher
open StackBlock (spots spots_mono clearSpot)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

/-- The ranges of the frame that change while the cache is filled. -/
def filling : List (Word × Nat) := [below, (80#64, 32), (256#64, 104)]

/-- The digest and the flag of the output cache. -/
def cache (exec : Word) : List (Word × Nat) := [(exec + 88#64, 32), (exec + 120#64, 1)]

variable {p : Permissions} {sp fs exec tx row data src : Word} {m : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {i : Nat} {out : TxOut}

/-- All ranges that change while the cache is filled are writable. -/
theorem cache_own (env : Env routine p sp m) (own : UserSpan p.writable (exec + 88#64) 33) :
    ∀ r ∈ cache exec ++ spots sp filling, UserSpan p.writable r.1 r.2 := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    have digest := own.field 0 32 (by decide)
    have mark := own.field 32 1 (by decide)
    rw [BitVec.add_assoc] at digest mark
    rcases mem with rfl | rfl
    · exact digest
    · exact mark
  · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
    exact env.store q.1 q.2 ((by decide : Within routine filling) q inside)

/-- The new cache holds the digest and a set flag. -/
theorem installed_cache (m : Memory) (exec src : Word) :
    Changes (cache exec) m (installed m exec src) ∧
      argument (installed m exec src) (exec + 88#64) 32#64 = argument m src 32#64 ∧
      readLE (installed m exec src) (exec + 120#64) 1 = 1 := by
  have mark : Changes [(exec + 120#64, 1)] m (storeLE 1 m (exec + 120#64) 1) :=
    Changes.framed (fun _ _ gap => gap.read_store _ _) (by simp)
  have hash := put32_changes (storeLE 1 m (exec + 120#64) 1) (exec + 88#64) (readLE m src 8)
    (readLE m (src + 8#64) 8) (readLE m (src + 16#64) 8) (readLE m (src + 24#64) 8)
  refine ⟨(mark.mono (by simp [cache])).trans (hash.mono (by simp [cache])), put32_copy, ?_⟩
  refine (hash.read fun r mem => ?_).trans (load1 _ _ _)
  rw [List.mem_singleton.mp mem]
  exact (DisjointRead.atOffsets exec (by decide) :
    DisjointRead (exec + 88#64) 32 (exec + 120#64) 1)

/-- Clearing the second context changes only that range. -/
theorem blank_changes (m : Memory) (a : Word) : Changes [(a, 104)] m (repeatWord m a 13 0) :=
  fun x away => repeatWord_outside (away (a, 104) (by simp))

/-- The hash of the output reaches the cache. -/
theorem filled (env : Env routine p sp m)
    (h : Point routine sp fs m (spots sp filling) g 1368#64 t) (header : g 3 = tx)
    (index : g 13 = word i) (object : g 12 = exec)
    (vector : UserSpan p.readable (tx + 24#64) 8)
    (vectorGap : Clear (spots sp filling) (tx + 24#64) 8)
    (rows : readLE m (tx + 24#64) 8 + word (40 * i) = row)
    (rec : OutputRow (user p) routine.zone sp m row data out)
    (area : Foreign routine p sp exec 121) (own : UserSpan p.writable (exec + 88#64) 33)
    (empty : readLE m (exec + 120#64) 1 = 0)
    (next : ∀ u, Point routine sp fs m (cache exec ++ spots sp filling)
        (put g 14 (sp + 256#64)) 1259#64 u →
      argument u.mem (exec + 88#64) 32#64 = Sha256.sha256 (Codec.encode out) →
      readLE u.mem (exec + 120#64) 1 = 1 →
      Served p (library p) post u) :
    Served p (library p) post t := by
  have inside : Within routine filling := by decide
  have w : Writer routine p sp 256#64 m (spots sp filling) :=
    env.writer inside (by simp [filling]) (by simp [filling]) (by decide) (by decide)
  have short := output_short rec.small
  have flag := area.field 120 1 (by decide)
  refine h.construct w (secondSite h (env.within h.mem inside))
    ((blank_changes t.mem (sp + 256#64)).mono (by simp [spots, filling]))
    (by decide) fun t1 h1 => ?_
  have e1 := env.within h1.mem inside
  refine h1.output w inside (rowSite h1.toPoint e1 rfl header index
    (by rw [h1.mem.read vectorGap]; exact rows) vector
    (rec.record.head 8 (by decide)).1) rec
    (by simp only [List.length_nil]; omega) (by decide) fun t2 h2 _ => ?_
  have e2 := env.within h2.mem inside
  refine h2.finalize w (dst := sp + 80#64) (digestSite h2.toPoint e2 rfl)
    (cleared_changes t2.mem (sp + 80#64)) (by simp [spots, filling])
    (Clear.single (DisjointRead.atOffsets sp (by decide))) (by simp [spots, filling])
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide)) (by decide)
    fun t3 h3 d3 => ?_
  refine Served.block (fillSite h3 (env.within h3.mem inside) object flag.1
    ((flag.keep h3.mem inside).trans empty) own) fun u hu => ?_
  obtain ⟨pc, top, tls, df, kept, mem⟩ := hu
  obtain ⟨change, val, full⟩ := installed_cache t3.mem exec (sp + 80#64)
  rw [← mem] at change val full
  exact next u ⟨pc, top, kept, tls, df,
    (h3.mem.mono fun r mem => List.mem_append_right _ mem).trans
      (change.mono fun r mem => List.mem_append_left _ mem)⟩ (val.trans d3) full

end BtcLean.Impl.ISA.X86.SchnorrHash
