import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.RV64.SchnorrHashFill

/-!
  # The signed output in the RV64 Taproot signature hash

  SINGLE without an output at the index of the signed input makes the
  routine return false. Otherwise the hash of that output is appended
  from the cache, which the routine fills if it is empty.

  Checked claims:
  * The context receives the hash of the signed output for SINGLE and
    nothing for the other hash types.
  * A filled cache and an empty cache give the same message.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spots_mono clearSpot)
open ShaReply (argument)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp exec tx row : Word} {m : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {annex : Option (List UInt8)} {ext : Option Script.Sighash.ScriptPathExtension}
  {bytes : List UInt8}

/-- The registers that the rest of the routine reads after SINGLE. -/
def settled : List Nat := [3, 4, 9, 19, 20, 23, 24, 27]

/-- The ranges of the frame that change up to the end of SINGLE. -/
def changing : List (Word × Nat) := writing ++ filling

/-- Writes to the message and to the cache are bounded together. -/
theorem changes_all {a b c : Memory} (one : Changes (spots sp writing) a b)
    (two : Changes (cache exec ++ spots sp filling) b c) :
    Changes (cache exec ++ spots sp changing) a c := by
  refine (one.mono fun r mem => List.mem_append_right _ ?_).trans (two.mono fun r mem => ?_)
  · simp only [spots, changing, List.map_append, List.mem_append] at mem ⊢
    exact .inl mem
  · simp only [spots, changing, List.map_append, List.mem_append] at mem ⊢
    exact mem.imp_right .inr

/-- The main context lies outside the cache and the second context. -/
theorem cache_clear (area : Foreign routine p sp exec 121) :
    Clear (cache exec ++ spots sp filling) (sp + ctxAt) 104 := by
  have fit : Within routine [(ctxAt, 104)] := by decide
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((area.field 88 32 (by decide)).2.clear fit (sp + ctxAt, 104) (by simp [spots])).flip
    · exact ((area.field 120 1 (by decide)).2.clear fit (sp + ctxAt, 104) (by simp [spots])).flip
  · exact clearSpot sp ctxAt 104 (by decide) r mem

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
theorem appended (env : Env routine p sp m) (h : At sp m g bytes k 748#64 t)
    (ctx : g 24 = sp + ctxAt) (cell : g 18 = exec + 88#64) (area : Foreign routine p sp exec 121)
    {x : List UInt8} (val : argument m (exec + 88#64) 32#64 = x) (room : k + 100 < 2 ^ 64)
    (next : ∀ u, At sp m g (bytes ++ x) (k + 32) 414#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine h.direct env (cachedSite h.toPoint (h.live env) ctx cell)
    (area.field 88 32 (by decide)) val (fun t2 h2 => ?_) (by omega)
  refine Served.block (singleJump h2.toPoint (h2.live env)) fun t3 h3 => ?_
  exact next t3 ⟨⟨h3.1, h3.2 ▸ h2.data⟩, h2.size⟩

/-- The hash of the signed output is appended for SINGLE. -/
theorem single (env : Env routine p sp m)
    (ops : Operands p.readable routine.zone sp m tx row i body input)
    (given : ExecData p.readable routine.zone sp m exec i body annex ext)
    (factor : Foreign routine p sp coreRV64InverseFiveBase 8)
    (inverse : readLE m coreRV64InverseFiveBase 8 = 14757395258967641293)
    (own : Span p.writable (exec + 88#64) 33)
    (slot : readLE m (sp + 0#64) 8 = scope kind)
    (h : At sp m g bytes k 406#64 t) (ctx : g 24 = sp + ctxAt) (header : g 8 = tx)
    (index : g 26 = word i) (object : g 19 = exec) (room : k + 100 < 2 ^ 64)
    (bad : isSingle kind = true → ¬i < body.outputs.val.length → ∀ u,
      Point routine sp m (spots sp writing) g 132#64 u → Served p (library p) post u)
    (next : (isSingle kind = true → i < body.outputs.val.length) → ∀ u g' heap,
      (∀ j ∈ settled, g' j = g j) → Changes (cache exec ++ spots sp changing) m heap →
      Env routine p sp heap →
      ExecData p.readable routine.zone sp heap exec i body annex ext →
      At sp heap g' (bytes ++ singleOutput body kind i) (k + 32) 414#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold singleOutput at next
  refine Served.block (singleSite h.toPoint (h.live env)
    ((h.mem.read (clearSpot sp 0#64 8 (by decide))).trans slot)) fun t1 h1 => ?_
  rw [scope_three] at h1
  cases one : isSingle kind with
  | false =>
    rw [one, ite_eq_right (by decide)] at h1
    rw [one, ite_eq_right (by decide), List.append_nil] at next
    have at_ : At sp m g bytes k 414#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    exact next (by simp) t1 g m (fun _ _ => rfl) Changes.refl env given (at_.weaken (by omega))
  | true =>
    rw [one, ite_eq_left rfl] at h1
    rw [one, ite_eq_left rfl] at next
    have at1 : At sp m g bytes k 714#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    have env1 := at1.live env
    have ops1 := ops.after at1.mem (by decide)
    have given1 := given.after at1.mem (by decide)
    have first := ops.header.field 24 8 (by decide)
    have flag := given.area.field 120 1 (by decide)
    refine Served.block (cacheSite at1.toPoint env1 header index object ops.valid.2
      (first.load ops.even (by decide))
      ((ops.header.field 32 8 (by decide)).load ops.even (by decide)) ops1.outputGap
      ops.outputCount ⟨by decide, factor.1⟩ ((factor.keep at1.mem (by decide)).trans inverse)
      ⟨Nat.mod_one _, flag.1⟩) fun t2 h2 => ?_
    obtain ⟨same, h2⟩ := h2
    by_cases lt : i < body.outputs.val.length
    swap
    · rw [ite_eq_right lt] at h2
      exact bad one lt t2 h2
    rw [ite_eq_left lt] at h2
    have reg (j : Nat) (ne : j ≠ 18) : put g 18 (exec + 88#64) j = g j := by
      simp [put, ne]
    have keep18 : ∀ j ∈ settled, put g 18 (exec + 88#64) j = g j := by
      intro j mem
      refine reg j ?_
      rintro rfl
      simp [settled] at mem
    rcases given1.single lt with empty | ⟨full, val⟩
    · rw [empty, beq_self_eq_true, ite_eq_left rfl] at h2
      obtain ⟨out, at_⟩ : ∃ out, body.outputs.val[i]? = some out :=
        ⟨_, List.getElem?_eq_getElem lt⟩
      obtain ⟨a, data, rows, even, rec⟩ := ops1.output out at_
      have hash : shaSingleOutput body.outputs.val i = Sha256.sha256 (Codec.encode out) := by
        simp [shaSingleOutput, at_]
      rw [← same] at empty rows rec
      have env2 : Env routine p sp t2.mem := same ▸ env1
      refine filled env2 (h2.rebase _) ((reg 8 (by decide)).trans header)
        ((reg 26 (by decide)).trans index) rfl ((reg 19 (by decide)).trans object)
        (first.load ops.even (by decide)) (first.2.clear (by decide)) rows even rec
        given.area own empty fun u pc top kept change val full => ?_
      have total := changes_all h2.mem change
      have env3 : Env routine p sp u.mem := env2.after change (cache_own env own)
      have given2 : ExecData p.readable routine.zone sp t2.mem exec i body annex ext :=
        same ▸ given1
      have given3 := given2.refill change (exec_clear given.area) fun _ =>
        .inr ⟨full, val.trans hash.symm⟩
      have data3 : Core.Sha.Buffered u.mem (sp + ctxAt) bytes :=
        (same ▸ at1.data : Core.Sha.Buffered t2.mem (sp + ctxAt) bytes).changes change
          (cache_clear given.area)
      have at3 : At sp u.mem _ bytes k 748#64 u :=
        ⟨⟨⟨pc, top, kept, Changes.refl⟩, data3⟩, h.size⟩
      refine appended env3 at3 ctx rfl given.area (val.trans hash.symm) room fun v hv => ?_
      refine next (fun _ => lt) v _ u.mem (fun j mem => ?_) total env3 given3 hv
      simp only [settled, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [full, ite_eq_right (by decide)] at h2
      have at2 : At sp m _ bytes k 748#64 t2 := ⟨⟨h2, same ▸ at1.data⟩, h.size⟩
      refine appended env at2 ctx rfl given.area ?_ room fun v hv =>
        next (fun _ => lt) v _ m keep18 Changes.refl env given hv
      exact ((at1.mem.argument ((given.area.field 88 32 (by decide)).2.clear
        (by decide))).symm.trans val)

end BtcLean.Impl.ISA.RV64.SchnorrHash
