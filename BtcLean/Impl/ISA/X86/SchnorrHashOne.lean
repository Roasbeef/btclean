import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.X86.SchnorrHashFill

/-!
  # The signed output in the x86-64 Taproot signature hash

  This joins the tests for SINGLE with the cache of the output hash.

  Checked claims:
  * The context receives the hash of the signed output exactly for
    SINGLE.
  * SINGLE without a matching output leads to the return of false.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots clearSpot)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs exec tx row : Word} {m l : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {annex : Option (List UInt8)} {ext : Option Script.Sighash.ScriptPathExtension}
  {bytes : List UInt8}

/-- The ranges of the frame that change up to the end of SINGLE. -/
def changing : List (Word × Nat) := working ++ filling

/-- Writes to the message and to the cache are bounded together. -/
theorem changes_all {a b c : Memory} (one : Changes (spots sp working) a b)
    (two : Changes (cache exec ++ spots sp filling) b c) :
    Changes (cache exec ++ spots sp changing) a c := by
  refine (one.mono fun r mem => List.mem_append_right _ ?_).trans (two.mono fun r mem => ?_)
  · simp only [spots, changing, List.map_append, List.mem_append] at mem ⊢
    exact .inl mem
  · simp only [spots, changing, List.map_append, List.mem_append] at mem ⊢
    exact mem.imp_right .inr

/-- A range of the frame lies outside the cache. It may also lie outside
the second context and the digest. -/
theorem cache_clear (area : Foreign routine p sp exec 121) (o : Word) (n : Nat)
    (fit : Within routine [(o, n)])
    (gap : ∀ r ∈ filling, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) :
    Clear (cache exec ++ spots sp filling) (sp + o) n := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((area.field 88 32 (by decide)).2.clear fit (sp + o, n) (by simp [spots])).flip
    · exact ((area.field 120 1 (by decide)).2.clear fit (sp + o, n) (by simp [spots])).flip
  · exact clearSpot sp o n gap r mem

/-- Filling the cache changes no earlier field of the object. -/
theorem exec_clear (area : Foreign routine p sp exec 121) :
    Clear (cache exec ++ spots sp filling) exec 88 := by
  have at_ {o : Word} {n : Nat} (fit : ∀ i : Fin 88, n ≤ (0#64 + BitVec.ofNat 64 i.val - o).toNat) :
      DisjointRead (exec + o) n exec 88 := by
    simpa only [BitVec.add_zero] using DisjointRead.atOffsets exec fit
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact at_ (o := 88#64) (n := 32) (by decide)
    · exact at_ (o := 120#64) (n := 1) (by decide)
  · exact (area.head 88 (by decide)).2.clear (by decide) r mem

/-- The cached hash is appended and the code leaves the block. -/
theorem appended (env : Env routine p sp m) (h : At sp fs m l g bytes k 1259#64 t)
    (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt) (object : g 12 = exec)
    (area : Foreign routine p sp exec 121)
    {x : List UInt8} (val : argument m (exec + 88#64) 32#64 = x) (room : k + 100 < 2 ^ 64)
    (next : ∀ u, At sp fs m l g (bytes ++ x) (k + 32) 669#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine h.direct env (cachedSite h.toPoint (h.live env) (h.slot.trans ctx) object)
    (area.field 88 32 (by decide)) val (fun t2 h2 => ?_) (by omega)
  refine Served.block (singleJump (h2.toPoint.rebase []) (h2.live env)) fun t3 h3 => ?_
  exact next t3 (h2.same h3.1)

/-- The hash of the signed output is appended for SINGLE. -/
theorem single (env : Env routine p sp m)
    (ops : Operands (user p) routine.zone sp m tx row i body input)
    (given : ExecData (user p) routine.zone sp m exec i body annex ext)
    (own : UserSpan p.writable (exec + 88#64) 33) (h : At sp fs m l g bytes k 658#64 t)
    (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt) (slot : readLE l (sp + 27#64) 1 = scope kind)
    (header : g 3 = tx) (index : g 13 = word i) (object : g 12 = exec) (room : k + 100 < 2 ^ 64)
    (bad : isSingle kind = true → ¬i < body.outputs.val.length → ∀ u,
      Point routine sp fs m (spots sp working) g 172#64 u → Served p (library p) post u)
    (next : (isSingle kind = true → i < body.outputs.val.length) → ∀ u heap low v,
      Changes (cache exec ++ spots sp changing) m heap → Env routine p sp heap →
      ExecData (user p) routine.zone sp heap exec i body annex ext →
      readLE low (sp + 8#64) 8 = sp + ctxAt →
      At sp fs heap low (put g 14 v) (bytes ++ singleOutput body kind i) (k + 32) 669#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold singleOutput at next
  refine Served.block (singleSite (h.toPoint.rebase []) (h.live env) (h.slot.trans slot))
    fun t1 h1 => ?_
  have h1 := h.same h1.1
  rw [scope_three] at h1
  cases one : isSingle kind with
  | false =>
    rw [one, ite_eq_right (by decide)] at h1
    rw [one, ite_eq_right (by decide), List.append_nil] at next
    exact next (by simp) t1 m l (g 14) Changes.refl env given ctx
      (by rw [put_same]; exact h1.weaken (by omega))
  | true =>
    rw [one, ite_eq_left rfl] at h1
    rw [one, ite_eq_left rfl] at next
    have env1 := h1.live env
    have ops1 := ops.after h1.mem (by decide)
    have given1 := given.after h1.mem (by decide)
    have first := ops.header.field 24 8 (by decide)
    have last := ops.header.field 32 8 (by decide)
    have flag := given.area.field 120 1 (by decide)
    by_cases lt : i < body.outputs.val.length
    swap
    · refine Served.block (cacheSite (cached := false) h1.toPoint env1 header index object
        ops.valid.2 first.1 last.1 ops1.outputGap ops.outputCount flag.1 fun yes => absurd yes lt)
        fun t2 h2 => ?_
      rw [ite_eq_right lt] at h2
      exact bad one lt t2 h2.2
    rcases given1.single lt with empty | ⟨full, val⟩
    · refine Served.block (cacheSite (cached := false) (h1.toPoint.rebase []) env1 header index
        object ops.valid.2 first.1 last.1 ops1.outputGap ops.outputCount flag.1
        fun _ => empty) fun t2 h2 => ?_
      rw [ite_eq_left lt, ite_eq_right (by decide)] at h2
      have h2 := h1.same h2.2
      have env2 := h2.live env
      have ops2 := ops.after h2.mem (by decide)
      have given2 := given.after h2.mem (by decide)
      obtain ⟨out, at_⟩ : ∃ out, body.outputs.val[i]? = some out :=
        ⟨_, List.getElem?_eq_getElem lt⟩
      obtain ⟨a, data, rows, _, rec⟩ := ops2.output out at_
      have hash : shaSingleOutput body.outputs.val i = Sha256.sha256 (Codec.encode out) := by
        simp [shaSingleOutput, at_]
      have same := h2.locals
      refine filled env2 (h2.toPoint.rebase _) header index object first.1
        (first.2.clear (by decide)) rows rec given.area own ?_ fun u pt val full => ?_
      · exact (flag.keep h2.mem (by decide)).trans
          ((flag.keep h1.mem (by decide)).symm.trans empty)
      have total := changes_all h2.mem pt.mem
      have env3 := env2.after pt.mem (cache_own env own)
      have given3 := given2.refill pt.mem (exec_clear given.area) fun _ =>
        .inr ⟨full, val.trans hash.symm⟩
      have data3 := h2.data.changes pt.mem
        (cache_clear given.area ctxAt 104 (by decide) (by decide))
      have ctx3 := (pt.mem.read (cache_clear given.area 8#64 8 (by decide) (by decide))).trans
        (h2.slot.trans ctx)
      have at3 : At sp fs u.mem u.mem _ bytes k 1259#64 u :=
        ⟨⟨pt.rebase _, data3⟩, h.size, Changes.refl⟩
      exact appended env3 at3 ctx3 object given.area (val.trans hash.symm) room fun v hv =>
        next (fun _ => lt) v _ _ _ total env3 given3 ctx3 hv
    · refine Served.block (cacheSite (cached := true) (h1.toPoint.rebase []) env1 header index
        object ops.valid.2 first.1 last.1 ops1.outputGap ops.outputCount flag.1
        fun _ => full) fun t2 h2 => ?_
      rw [ite_eq_left lt, ite_eq_left rfl] at h2
      refine appended env (h1.same h2.2) ctx object given.area ?_ room fun v hv =>
        next (fun _ => lt) v m l (g 14) Changes.refl env given ctx (by rw [put_same]; exact hv)
      exact ((h1.mem.argument ((given.area.field 88 32 (by decide)).2.clear
        (by decide))).symm.trans val)

end BtcLean.Impl.ISA.X86.SchnorrHash
