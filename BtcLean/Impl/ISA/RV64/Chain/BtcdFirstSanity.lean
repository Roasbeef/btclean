import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockBody
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFront
import BtcLean.Impl.ISA.RV64.Chain.BtcdNewTransactions
import BtcLean.Impl.ISA.RV64.Chain.Go.FirstList
import BtcLean.Impl.ISA.RV64.Chain.Go.Regain
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Chain.SanityMore

/-!
  # btcd's checkBlockSanity for a block without a list on RV64

  A block from the network has no btcutil.Tx structures yet. The function makes them behind
  the check of the header. From there on they are inputs like the block itself.

  Checked claims:
  * `leads_firstSanity`: the function gives the same verdict as for a block with a list. If
    it accepts, then the block has a complete list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory}
  {d p : Word} {len cap : Nat} {limit : Int} {times : Nat → Prop} {b : BtcLean.Block}

/-- This pays for the check of a block with these transactions and for the list. -/
def firstCost (G : Program) (V : SetView) (txs : List Tx) : Nat :=
  16 * G.fee + (G.fee + 16 * txs.length + txs.length * G.fee + bodyCost G V txs)

/-- The result of the check. If the function returns nil, the block at `a` has a list. -/
def FirstVerdict (G : Program) (S : Given) (m : Memory) (a : Word) (b : BtcLean.Block)
    (limit : Int) (check : Bool) (times : Nat → Prop) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ error, SanityVerdict limit b.header check times error ∧
    Verdict (error = none ∧ BodyChecked b) (q 10) ∧
      (error = none ∧ BodyChecked b → ∃ d bs new, FirstList G S m heap a b d bs new)

/-- The rest of the run behind the list, as a run of its own. -/
def listedCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx) (cost : Nat) :
    SanityCall where
  A := ⟨r 2, [(r 2 + 18446744073709551040#64, 576),
    (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs, cost, m⟩
  r := r
  sp := r 2 + 18446744073709551040#64
  bs := bs
  txs := txs
  hs := []

set_option maxRecDepth 65536 in
/-- checkBlockSanity gets a block without a list, the limit, a clock and the flags. -/
theorem leads_firstSanity (libs : SanityLibs G S V p times) (code : SanityCode G m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (r 10 + 72#64, 32)] [] (G.deep + 584 + 576)
      (firstCost G V b.txs.val))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) (box : NewBlockAt G S m (r 10) b)
    (max : BigAt G S (r 11) d len cap limit) (source : r 12 = 0x5d9970#64) (clock : r 13 = p)
    (size : b.size < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ (Returned G ⟨btcdRV64BlockSanityBase, r, m⟩
      [(r 2 + 8#64, 40), (r 10 + 72#64, 32)] (firstCost G V b.txs.val)
      (FirstVerdict G S m (r 10) b limit (r 14 &&& 2#64 == 0#64) times)) := by
  have shown : Shown G.p.readable 8 (r 10, 8) := by
    have := box.shown
    region
  have gap : Apart (r 2 + 8#64, 40) (r 10 + 72#64, 32) := ready.separate.1 _ List.mem_cons_self
  have able := ready.able
  have held := ready.held
  rw [List.forall_mem_cons] at able held
  have ready' : Ready G S r m ([(r 2 + 8#64, 40)] ++ boxCells []) [] (G.deep + 584 + 576)
      (firstCost G V b.txs.val) := { ready with
    able := List.forall_mem_singleton.mpr able.1
    held := List.forall_mem_singleton.mpr held.1
    separate := ⟨List.forall_mem_nil _, trivial⟩ }
  refine leads_sanityFront (bs := []) (txs := []) (hs := []) libs code ready' args shown
    (box.own.part (by region)) box.msg max source clock size .nil
    (fun s error verdict no back => back.wider
      (fun s mem => ⟨s, List.mem_append_left [_] mem, .refl⟩) le_rfl fun value => ⟨error, verdict,
      ⟨fun yes => absurd yes.2.length (no yes.1), fun _ => value⟩,
      fun yes => absurd yes.2.length (no yes.1)⟩) fun verdict fits room q heap st => ?_
  obtain ⟨now, -, codes, top, thread, back, self, msg_⟩ := st
  obtain ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩ := codes
  obtain ⟨frame, args', -, -, link, thread'⟩ := room
  dsimp only [sanityCall] at now top thread back self msg_ frame args' link thread'
  have same := now.unchanged (s := (r 10 + 72#64, 32)) (held.2 _ List.mem_cons_self) (by
    change Away _ [(r 2 + 8#64, 40)]
    exact List.forall_mem_singleton.mpr gap.symm)
  replace now : Now G S ⟨r 2, [(r 2 + 8#64, 40), (r 10 + 72#64, 32)], firstCost G V b.txs.val, m⟩
      (r 2 + 18446744073709551040#64) (G.deep + 584)
      [(r 2 + 18446744073709551040#64, 576), (r 2 + 18446744073709551040#64 + 584#64, 40),
        (r 10 + 72#64, 32)]
      [(r 2 + 18446744073709551040#64, 576), (r 2 + 18446744073709551040#64 + 584#64, 40),
        (r 10 + 72#64, 32)] []
      (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee + bodyCost G V b.txs.val) heap :=
    now.regain able.2 held.2
  have box' : NewBlockAt G S heap (r 10) b := { box with
    empty := (read_agree fun x hit => same x ((show Part (r 10 + 80#64, 8) (r 10 + 72#64, 32) by
      region) x hit)).trans box.empty
    flag := (read_agree fun x hit => same x ((show Part (r 10 + 96#64, 1) (r 10 + 72#64, 32) by
      region) x hit)).trans box.flag }
  have newer {s : Word × Nat} {later : Memory} (fresh : Fresh G heap later [] s) :
      Fresh G m later [] s := now.newer fresh
  have far {s : Word × Nat} {later : Memory} (fresh : Fresh G heap later [] s) :
      Away s [(r 2 + 18446744073709551040#64, 576), (r 2 + 18446744073709551040#64 + 584#64, 40),
        (r 10 + 72#64, 32)] := now.away fresh (fun s mem => ⟨s, mem, .refl⟩) others_nil
  have rt := libs.rt
  have types := libs.types'
  have away := ready.frame (n := 576) (by omega)
  simp only [subLiteral, List.append_nil] at away
  have count := fits.2.1
  simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at count
  have paid := Nat.le_add_right (G.fee + 16 * b.txs.val.length + b.txs.val.length * G.fee)
    (bodyCost G V b.txs.val)
  go_run
  go_call leads_newTransactions with q later ⟨e, bs, at10, at11, at12, list⟩
  rw [Nat.add_sub_cancel_left] at now
  have clear := listRanges_away (a := r 10) (d := e) (n := b.txs.val.length) (bs := bs)
    (l := [(r 2 + 18446744073709551040#64, 576), (r 2 + 18446744073709551040#64 + 584#64, 40)])
    (by region) (fun s mem => far list.fresh s (List.mem_append_left [_] mem))
    fun t one s mem => far (list.boxes.fresh t one) s (List.mem_append_left [_] mem)
  have cells := list.cells fun s mem x hit other =>
    far (list.boxes.fresh s mem) (r 10 + 72#64, 32) (by simp) x hit
      ((show Part (r 10 + 72#64, 25) (r 10 + 72#64, 32) by region) x other)
  have far' {s : Word × Nat} (mem : s ∈ boxRanges bs) :
      Away s [(r 2 + 18446744073709551040#64, 576),
        (r 2 + 18446744073709551040#64 + 584#64, 40)] := fun t one =>
    far (list.boxes.fresh s mem) t (List.mem_append_left [_] one)
  replace list : NewTxList G S m later (r 10) e bs b.txs.val := { list with
    fresh := newer list.fresh
    boxes := { list.boxes with fresh := fun s mem => newer (list.boxes.fresh s mem) } }
  have grown := now.grows list.boxes.fresh
  have cover : Covered ([(r 2 + 18446744073709551040#64, 576),
      (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs)
      (boxRanges bs ++ [(r 2 + 18446744073709551040#64, 576),
        (r 2 + 18446744073709551040#64 + 584#64, 40), (r 10 + 72#64, 32)]) := fun s mem => by
    rcases List.mem_append.mp mem with one | one
    · exact ⟨s, List.mem_append_right _ (List.mem_append_left [_] one), .refl⟩
    · obtain ⟨c, two, rfl⟩ := List.mem_map.mp one
      exact ⟨(c, 64), List.mem_append_left _ (List.mem_map_of_mem two), by region⟩
  have aside : ∀ s ∈ [(r 2 + 18446744073709551040#64, 576),
      (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs,
      Away s (listedRanges (r 10) e b.txs.val.length bs) := fun s mem =>
    (List.mem_append.mp mem).elim (fun one t two x hit other => clear t two s one x other hit)
      (cells s)
  have onward := grown.keep (K := listedRanges (r 10) e b.txs.val.length bs)
    (w' := [(r 2 + 18446744073709551040#64, 576),
      (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs)
    (l' := [(r 2 + 18446744073709551040#64, 576),
      (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs)
    (list.lasting now.first (((box.off).lasting (now.held (r 10 + 72#64, 32) (by simp))).part
      (by region))) cover cover aside
  have still := now.world.still
  have more : Extends S (S.keep later (listedRanges (r 10) e b.txs.val.length bs)) :=
    extends_keep still
  have block := list.block still box.shown box.own box.msg
  have apart : (boxCells bs).Pairwise Apart := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp list.boxes.apart).imp fun {c c'} h => ?_)
    exact fun x hit meet => h x ((show Part (c + 8#64, 24) (c, 64) by region) x hit)
      ((show Part (c' + 8#64, 24) (c', 64) by region) x meet)
  have inner {s : Word × Nat} (mem : s ∈ boxCells bs) :
      s ∈ [(r 2 + 18446744073709551040#64, 576),
        (r 2 + 18446744073709551040#64 + 584#64, 40)] ++ boxCells bs := List.mem_append_right _ mem
  have boxes : Boxes G (S.keep later (listedRanges (r 10) e b.txs.val.length bs))
      (listedCall r later bs b.txs.val (bodyCost G V b.txs.val)).A
      (r 2 + 18446744073709551040#64) [(r 2 + 18446744073709551040#64, 576),
        (r 2 + 18446744073709551040#64 + 584#64, 40)] bs b.txs.val [] [] later := {
    pool := {
      able := fun s mem => onward.able s (inner mem)
      held := fun s mem => onward.held s (inner mem)
      mine := fun s mem => onward.mine s (inner mem)
      away := fun s mem => by
        obtain ⟨c, one, rfl⟩ := List.mem_map.mp mem
        exact fun t two x hit => far' (List.mem_map_of_mem one) t two x
          ((show Part (c + 8#64, 24) (c, 64) by region) x hit) }
    held := List.forall_mem_nil _
    away := List.forall_mem_nil _
    fresh := List.forall_mem_nil _
    clear := fun _ _ => List.forall_mem_nil _
    apart := apart
    caches := list.boxes.boxes.imp fun c tx box => ⟨.inl box.id, .inl box.wid, .inl box.flag⟩ }
  have room : SanityRoom G (listedCall r later bs b.txs.val (bodyCost G V b.txs.val)) :=
    ⟨frame, args', by
      change r 2 = r 2 + 18446744073709551040#64 + 576#64
      simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero], rfl, link, thread'⟩
  have state : SanityState G (S.keep later (listedRanges (r 10) e b.txs.val.length bs))
      (listedCall r later bs b.txs.val (bodyCost G V b.txs.val)) [] (bodyCost G V b.txs.val) q
      later := by
    refine ⟨onward.less (fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩)
      (fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩) (fun _ mem => nomatch mem) le_rfl
      le_rfl, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, ?_, by tx_fact, ?_,
      ?_, ?_⟩ <;> dsimp only [listedCall]
    · with_reducible assumption
    · simp only [readMemory]
    · simp only [readMemory]
    · rw [more.data (box.own.part (by region))]
      simp only [readMemory]
  have slot (i : Nat) (lt : i < b.txs.val.length) :
      bs[i]? = some (readLE later (e + BitVec.ofNat 64 (8 * i)) 8) := by
    have lt : i < bs.length := by rwa [list.boxes.boxes.length_eq]
    rw [list.boxes.slots i lt, List.getElem?_eq_getElem lt]
  have body := leads_sanityBody (c := listedCall r later bs b.txs.val (bodyCost G V b.txs.val))
    (b := b) (cap := b.txs.val.length) (libs.more more) room block rfl
    (fun i lt => by
      change bs[i]? = some (readLE later (readLE later (r 10 + 72#64) 8 + _) 8)
      rw [list.ptr]
      exact slot i lt) size fits le_rfl (by omega) state (at10.trans list.ptr.symm) at11 at12
  refine body.mono fun t back => grown.onward cover back fun value => ?_
  have kept := back.still onward.world ready.stack.high onward.able
  refine ⟨none, verdict, ⟨fun yes => value.1.1 yes.2, fun no => value.1.2 fun body =>
    no ⟨rfl, body⟩⟩, fun yes => ?_⟩
  obtain ⟨new, fresh, caches⟩ := value.2 yes.2
  have array : Within (S.keep later (listedRanges (r 10) e b.txs.val.length bs)).I
      (e, 8 * b.txs.val.length) := keep_within (List.mem_cons_of_mem _ List.mem_cons_self)
  have later' {s : Word × Nat} (fresh : Fresh G m later [] s) : Fresh G m t.mem [] s := fun x hit =>
    ⟨(fresh x hit).1, (fresh x hit).2.1, back.live x (fresh x hit).2.2.1, (fresh x hit).2.2.2⟩
  exact ⟨e, bs, new, {
    block := Extends.listed (S := S.keep later (listedRanges (r 10) e b.txs.val.length bs))
      ⟨fun _ own => own, kept⟩ block
    ptr := (read_still kept (keep_within List.mem_cons_self) (by region)).trans list.ptr
    slots := fun i lt => (slot i lt).trans (congrArg some (read_still kept array
      (Part.at_ (s := (e, _)) _ _ (by
        have := Nat.mod_le (8 * i) (2 ^ 64)
        rw [BitVec.toNat_ofNat]
        dsimp only
        omega))).symm)
    fresh := List.forall_mem_cons.mpr ⟨later' list.fresh, fun s mem =>
      later' (list.boxes.fresh s mem)⟩
    away := cells
    apart := apart
    caches := ⟨fun s mem => grown.newer (fresh s mem), caches⟩ }⟩

end BtcLean.Impl.ISA.RV64.Chain
