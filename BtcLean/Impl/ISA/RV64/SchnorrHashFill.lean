import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.RV64.SchnorrHashSigned
import BtcLean.Impl.ISA.RV64.SchnorrHashSingle

/-!
  # Filling the output cache in the RV64 Taproot signature hash

  The routine hashes the signed output in a second context. It copies the
  digest into the caller's execution data and sets the flag of the cache.

  Checked claims:
  * The cache receives the SHA-256 hash of the encoded output and its
    flag.
  * Only the cache, the second context, the digest buffer and the stack
    below the frame change.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Core.Bip143 (OutputRow)
open Eval.WitnessHash (below wipe wipe_changes context)
open Hasher
open StackBlock (spots spots_mono clearSpot)
open ShaReply (argument)
open CoreSha (library saved)

set_option maxRecDepth 65536

/-- The ranges of the frame that change while the cache is filled. -/
def filling : List (Word × Nat) := [below, (56#64, 32), (224#64, 104)]

/-- The digest and the flag of the output cache. -/
def cache (exec : Word) : List (Word × Nat) := [(exec + 88#64, 32), (exec + 120#64, 1)]

variable {p : Permissions} {sp exec tx row data : Word} {m : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {i : Nat} {out : TxOut}

/-- All ranges that change while the cache is filled are writable. -/
theorem cache_own (env : Env routine p sp m) (own : Span p.writable (exec + 88#64) 33) :
    ∀ r ∈ cache exec ++ spots sp filling, Span p.writable r.1 r.2 := by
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

/-- The flag is stored after the digest. -/
theorem marked (h : Point routine sp m (cache exec ++ spots sp filling) g 938#64 t)
    (env : Env routine p sp t.mem) (object : g 19 = exec)
    (own : Span p.writable (exec + 120#64) 1) :
    CheckedArrives p t (fun u => u.pc = here + 748#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = g j) ∧ Changes (cache exec ++ spots sp filling) m u.mem ∧
      argument u.mem (exec + 88#64) 32#64 = argument t.mem (exec + 88#64) 32#64 ∧
      readLE u.mem (exec + 120#64) 1 = 1) := by
  obtain ⟨u, path, pc, top, kept, mem⟩ := flagSite h env object ⟨Nat.mod_one _, own⟩
  have last : Changes [(exec + 120#64, 1)] t.mem u.mem := by
    rw [mem]
    exact Changes.framed (fun _ _ gap => gap.read_store _ _) (by simp)
  refine ⟨u, path, pc, top, kept,
    h.mem.trans (last.mono fun r mem => ?_), last.argument fun r mem => ?_, ?_⟩
  · rw [List.mem_singleton.mp mem]
    simp [cache]
  · rw [List.mem_singleton.mp mem]
    exact (DisjointRead.atOffsets exec (by decide) :
      DisjointRead (exec + 120#64) 1 (exec + 88#64) 32)
  · rw [mem]
    simp [readLE, storeLE]

/-- The hash of the output reaches the cache. -/
theorem filled (env : Env routine p sp m)
    (h : Point routine sp m (spots sp filling) g 830#64 t) (header : g 8 = tx)
    (index : g 26 = word i) (cell : g 18 = exec + 88#64) (object : g 19 = exec)
    (vector : DataAccess p.readable (tx + 24#64) 8)
    (vectorGap : Clear (spots sp filling) (tx + 24#64) 8)
    (rows : readLE m (tx + 24#64) 8 + word (40 * i) = row) (aligned : row.toNat % 8 = 0)
    (rec : OutputRow p.readable routine.zone sp m row data out)
    (area : Foreign routine p sp exec 121) (own : Span p.writable (exec + 88#64) 33)
    (empty : readLE m (exec + 120#64) 1 = 0)
    (next : ∀ u, u.pc = here + 748#64 → u.regs 2 = sp →
      (∀ j ∈ saved, u.regs j = put (put g 21 (sp + 224#64)) 8 (sp + 56#64) j) →
      Changes (cache exec ++ spots sp filling) m u.mem →
      argument u.mem (exec + 88#64) 32#64 = Sha256.sha256 (Codec.encode out) →
      readLE u.mem (exec + 120#64) 1 = 1 →
      Served p (library p) post u) :
    Served p (library p) post t := by
  have inside : Within routine filling := by decide
  have w : Writer routine p sp 224#64 m (spots sp filling) :=
    env.writer inside (by simp [filling]) (by simp [filling]) (by decide) (by decide) (by decide)
  have short := output_short rec.small
  have flag := area.field 120 1 (by decide)
  have flagRead : DataAccess p.readable (exec + 120#64) 1 := ⟨Nat.mod_one _, flag.1⟩
  refine h.construct w (secondSite h (env.within h.mem inside))
    (spots_mono (wipe_changes (z := (224#64, 104)) (by decide) t.mem) (by simp [filling]))
    (by decide) fun t1 h1 => ?_
  have e1 := env.within h1.mem inside
  refine h1.output w inside (rowSite h1.toPoint e1 rfl header index
    (by rw [h1.mem.read vectorGap]; exact rows) vector
    ⟨aligned, (rec.record.head 8 (by decide)).1⟩) rec aligned
    (by simp only [List.length_nil]; omega) (by decide) fun t2 h2 => ?_
  have e2 := env.within h2.mem inside
  refine h2.finalize w (dst := sp + 56#64) (digestSite h2.toPoint e2 rfl)
    (wipe_changes (z := (56#64, 32)) (by decide) t2.mem) (by simp [spots, filling])
    (clearSpot sp 224#64 104 (by decide)) (by simp [spots, filling])
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide)) (by decide)
    fun t3 h3 d3 => ?_
  have e3 := env.within h3.mem inside
  have wide := cache_own env own
  have hash := area.field 88 32 (by decide)
  have h3' : Point routine sp m (cache exec ++ spots sp filling) _ 906#64 t3 :=
    ⟨h3.pc, h3.top, h3.kept, h3.mem.mono fun r mem => List.mem_append_right _ mem⟩
  refine h3'.copy env wide (List.mem_append_right _ (by simp [spots, filling]))
    (fillSite h3' e3 rfl cell object flagRead ((flag.keep h3.mem inside).trans empty))
    Changes.refl (by simp [cache]) (env.load 56#64 32 (by decide))
    ((hash.2.clear inside) (sp + 56#64, 32) (by simp [spots, filling])).flip
    (DisjointRead.atOffsets sp (by decide))
    ((hash.2.clear inside) (sp + below.1, below.2) (by simp [spots, filling])) (by decide)
    fun t4 h4 d4 _ => ?_
  obtain ⟨u, path, pc, top, kept, change, val, full⟩ :=
    marked h4 (env.after h4.mem wide) object
      (wide (exec + 120#64, 1) (by simp [cache]))
  exact .code path (next u pc top kept change (val.trans (d4.trans d3)) full)

end BtcLean.Impl.ISA.RV64.SchnorrHash
