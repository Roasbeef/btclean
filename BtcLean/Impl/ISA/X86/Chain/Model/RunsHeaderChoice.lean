import BtcLean.Impl.ISA.RV64.Chain.Model.RunsHeaderChoice
import BtcLean.Impl.ISA.X86.Chain.BtcdHeaderChoice
import BtcLean.Impl.ISA.X86.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.X86.Chain.Model.GenesisState
import BtcLean.Impl.ISA.X86.Chain.Model.Prepared

/-!
  # btcd's maybeAcceptBlockHeader runs in the simple program on x86-64

  The BlockChain only knows the genesis block of its network. The BlockChain, the
  node of the genesis block and the new header are inputs. The block index and the
  view of the header chain lie behind them.

  Checked claims:
  * `holds_header`: the bytes of a header are a header for this machine.
  * `runs_headerChoice`: maybeAcceptBlockHeader returns for each network and each
    new header, and it follows the best valid header chain. So its theorem says
    something. The function leaves the same kind of state behind, so the theorem
    also covers the headers that come later.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (HeaderChoice HeaderStore HeadersAt)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds Usable chainBytes chainBytes_length chainOffset
  chainOffset_le digits genesisStore genesisTree genesisTree_cases genesisTree_choice
  genesisTree_length genesisTree_tree headerBytes headerBytes_length le_length paramsBytes
  paramsBytes_length)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt Extends Given IndexView Off ParamsAt VersionsAt
  flagWord keep_within statusOf)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Go Wide

/-- The genesis block, a new header, the parameters of the network and a BlockChain
whose clock shows `now`. -/
def choiceBytes (P : HeaderChainParams) (h : BlockHeader) (now : Nat) : List (BitVec 8) :=
  let b := 0x0f001000 + chainOffset P.pow
  (chainBytes 0x0f001000 [P.genesis] ++ headerBytes (0x0f001000 + 256) h) ++
    (paramsBytes (0x0f001000 + 384) P.pow P.version ++
      blockChain (0x0f001000 + 384) now (b + 256) (b + 320) P.pow)

variable {S : Given} {P : HeaderChainParams} {h : BlockHeader} {now : Nat}

/-- The number of the bytes. -/
theorem choiceBytes_length : (choiceBytes P h now).length = chainOffset P.pow + 240 := by
  simp only [choiceBytes, chainOffset, List.length_append, headerBytes_length, paramsBytes_length,
    blockChain_length, chainBytes_length (l := [P.genesis]) (show 1 ≤ 4096 by decide),
    List.length_singleton]
  omega

/-- The bytes give a header. Its time zone is UTC. -/
theorem holds_header {a : Nat} (at_ : Holds S a (headerBytes a h)) (even : a % 8 = 0)
    (near : Near S) : HeaderAt simple S (BitVec.ofNat 64 a) h := by
  have old := at_.header even
  have zone := at_.right.right.right.right.right.right.left
  simp only [List.length_map, h.prevBlockHash.length_val, h.merkleRoot.length_val, le_length,
    Nat.add_assoc, Nat.reduceAdd] at zone
  have zone := zone.number (by decide) (by decide)
  rw [BitVec.ofNat_add] at zone
  exact {
    shown := near_shown near old.own old.shown
    own := old.own
    version := old.version
    previous := near_text near old.previous
    root := near_text near old.root
    nanos := old.nanos
    time := old.time
    zone := .inl zone
    bits := old.bits
    nonce := old.nonce }

/-- The bytes give all of these objects. -/
theorem holds_choice (at_ : Holds S 0x0f001000 (choiceBytes P h now)) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) (soon : now < 2 ^ 40)
    (low : ∀ x, S.I x → x.toNat < 0x10000000) :
    ChainAt simple.base S 0x0f001000#64 [P.genesis] ∧ Within S.I (0x0f001000#64, 256) ∧
      HeaderAt simple S 0x0f001100#64 h ∧
      ParamsAt simple.base S 0x0f001180#64 P.pow ∧ VersionsAt S 0x0f001180#64 P.version ∧
      ChainFields S (BitVec.ofNat 64 (0x0f001000 + chainOffset P.pow)) 0x0f001180 now
        (0x0f001000 + chainOffset P.pow + 256) (0x0f001000 + chainOffset P.pow + 320) P.pow := by
  have near : Near S := fun x own => (low x own).trans (by decide)
  have offset := chainOffset_le usable.limit
  have size : (chainBytes 0x0f001000 [P.genesis]).length = 256 :=
    chainBytes_length (show 1 ≤ 4096 by decide)
  have chain := at_.left.left.chain (serve := fun _ t => t) (by decide)
    (by decide) (show 1 ≤ 4096 by decide)
  have head := at_.left.right
  have params := at_.right.left
  have object := at_.right.right
  rw [size] at head
  simp only [List.length_append, size, headerBytes_length, paramsBytes_length] at params object
  have eq : 0x0f001000 + (256 + 128) + (200 + 8 * digits P.pow.powLimit) =
      0x0f001000 + chainOffset P.pow := by
    rw [chainOffset]
    omega
  rw [eq] at object
  exact ⟨near_chain low chain, at_.left.left.within size.ge, holds_header head (by decide) near,
    near_params near (params.params (serve := fun _ t => t) (by decide) usable.limit usable.small
      usable.long usable.some),
    params.versions small, holds_blockChain object usable.small (by omega)⟩

/-- What the function needs to know about this BlockChain at `b`. -/
theorem choice_given {S' : Given} {u : Nat → Word} {m : Memory} {l : List (BitVec 8)}
    {spill depth calls base : Nat} {b : Word} (call : Called S u m l spill depth calls)
    (e : Extends S S') (params : ParamsAt simple.base S 0x0f001180#64 P.pow)
    (versions : VersionsAt S 0x0f001180#64 P.version)
    (object : ChainFields S' b 0x0f001180 now (base + 256) (base + 320) P.pow)
    (usable : Usable P.pow) (soon : now < 2 ^ 40) (low : b.toNat + 432 ≤ 0x10000000)
    (even : b.toNat % 8 = 0) (high : 0x0f001000 ≤ b.toNat) (own : Within S'.I (b + 256#64, 16))
    (table : readLE S'.start (b + 256#64) 8 = databaseTable) (at_ : b = BitVec.ofNat 64 base) :
    HeaderGiven simple indexMaps P S' b (b + 256#64) (b + 320#64) 0#64 0#64 (· = now)
      (fun _ _ => true) (· = none) := by
  have index : BitVec.ofNat 64 (base + 256) = b + 256#64 := by rw [BitVec.ofNat_add, at_]
  have view : BitVec.ofNat 64 (base + 320) = b + 320#64 := by rw [BitVec.ofNat_add, at_]
  have fits {k n : Nat} (le : k + n ≤ 432) (step : k % 8 = 0) :=
    page_range (b := b) low even high le step
  have zero : b + 0#64 = b := BitVec.add_zero _
  have types := call.types
  have tables := call.tables
  have globals := call.globals
  exact {
    types := ⟨e.constant types.bigInt, e.constant types.word, e.constant types.limb,
      e.constant types.ruleError, e.constant types.hash, e.constant types.time,
      e.constant types.int64, e.constant types.blockNode⟩
    logs := ⟨e.constant call.logTypes.one, e.constant call.logTypes.two,
      e.constant call.logTypes.three⟩
    four := e.constant call.four
    pointer := e.constant call.pointer
    closure := e.constant call.closure
    tables := ⟨e.table tables.medianTime, e.table tables.blockNode, e.table tables.chain⟩
    globals := {
      zone_shown := globals.zone_shown
      zone_own := e.within globals.zone_own
      zone := (e.read globals.zone_own).trans globals.zone
      one := by
        obtain ⟨a, d, len, cap, big⟩ := globals.one
        exact ⟨a, d, len, cap, e.global big⟩
      most := by
        obtain ⟨a, d, len, cap, big⟩ := globals.most
        exact ⟨a, d, len, cap, e.global big⟩ }
    logger := ⟨_, _, _, _, logger_more e call.logger, logger_more e call.info⟩
    places := {
      shown := (fits (k := 160) (by decide) rfl).1.toShown
      own := object.own.part (by region)
      index := object.index.trans index
      view := object.view.trans view
      object := (fits (k := 256) (by decide) rfl).1
      object' := (fits (k := 320) (by decide) rfl).1
      off := (fits (k := 256) (by decide) rfl).2
      off' := (fits (k := 320) (by decide) rfl).2 }
    net := {
      shown := zero ▸ (fits (k := 0) (by decide) rfl).1.toShown
      field := object.own.part (by region)
      own := object.own.part (by region)
      params := by
        rw [object.params]
        exact e.params params
      least := object.least
      most := object.most
      interval := object.interval
      some := usable.some
      few := by
        have : P.pow.interval ≤ P.pow.targetTimespan := Nat.div_le_self ..
        have := usable.small
        omega }
    versions := by
      rw [object.params]
      exact e.versions params versions
    clock := ⟨_, object.own.part (by region), object.table, object.clock, by
      have := simple_clock (BitVec.ofNat 64 now)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (soon.trans (by decide)), Nat.mod_eq_of_lt soon]
        at this⟩
    checks := checkpoints_none (fits (k := 8) (by decide) rfl).1.toShown
      (object.own.part (by region)) object.none (fits (k := 240) (by decide) rfl).1
    database := ⟨_, database rfl (e.constant call.update) (fits (k := 256) (n := 16) (by decide)
      rfl).1.aligned (by bv_omega) own table⟩ }

/-- maybeAcceptBlockHeader returns in this program. It starts with the genesis block
and keeps the best valid header chain. -/
theorem runs_headerChoice (P : HeaderChainParams) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : (P.pow.deriveTarget P.genesis.bits).isSome)
    (fixed : P.pow.noRetargeting = true → P.genesis.bits = P.pow.powLimitCompact)
    (h : BlockHeader) (new : h.hash ≠ P.genesis.hash) (now : Nat) (soon : now < 2 ^ 40)
    (skip : Bool) (f : Flags) (fs : Word) :
    ∃ (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (m : Memory) (i v : Word)
      (s : HeaderStore), HeaderAt G S (u 3) h ∧ u 1 = 0#64 ∧ u 7 = flagWord skip ∧
      HeadersAt G.base V P S m i v s (genesisTree P) P.genesis.hash ∧
      Leads G.p G.lib ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
        (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
          (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) (85 * G.fee) fun q heap =>
            ∃ N s' T' H', HeadersAt G.base V P (S.keep heap N) heap i v s' T' H' ∧
              HeaderChoice P T' (statusOf (S.keep heap N) s'.node) s'.waits H' ∧
              ∃ status' pending', NodeOutcome G P m false true skip (· = now) (fun _ _ => true)
                (· = .none) (genesisTree P) (statusOf S s.node) s.waits P.genesis.hash h q heap T'
                status' pending' H') := by
  have low := chainOffset_le usable.limit
  have size := choiceBytes_length (P := P) (h := h) (now := now)
  obtain ⟨S, u, m, args, call⟩ := exists_call (choiceBytes P h now) (by omega)
    (fun k => if k = 0 then BitVec.ofNat 64 (0x0f001000 + chainOffset P.pow) else
      if k = 3 then 0x0f001100#64 else if k = 1 then 0#64 else flagWord skip)
    (spill := 24) (depth := 816 + 256) (calls := 85) (by decide) (by decide) (by decide)
  have u0 := args 0 (by decide)
  have u3 := args 3 (by decide)
  have u1 := args 1 (by decide)
  have u7 := args 7 (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at u0 u3 u1 u7
  obtain ⟨chain, node, head, params, versions, object⟩ :=
    holds_choice call.holds usable small soon call.low
  obtain ⟨base, base_⟩ : ∃ n, n = 0x0f001000 + chainOffset P.pow := ⟨_, rfl⟩
  have even : chainOffset P.pow % 8 = 0 := by
    rw [chainOffset]
    omega
  rw [← base_] at u0 object
  have nat : (u 0).toNat = base := by
    rw [u0, BitVec.toNat_ofNat]
    omega
  rw [← u0] at object
  have ready := call.ready 192 (by decide)
  have behind : BitVec.ofNat 64 (0x0f001000 + (choiceBytes P h now).length) = u 0 + 240#64 := by
    rw [size, ← Nat.add_assoc, ← base_, BitVec.ofNat_add, u0]
  rw [behind] at ready
  have total := pageBytes_length base 0x0f001000 P.genesis.hash
  obtain ⟨m', at_⟩ : ∃ m' : Memory, m' = fun x => if (x - (u 0 + 240#64)).toNat < 192 then
    (pageBytes base 0x0f001000 P.genesis.hash).getD (x - (u 0 + 240#64)).toNat 0 else m x :=
    ⟨_, rfl⟩
  have writes : Changes [(u 4 + 8#64, 24), (u 0 + 240#64, 192)] m m' := fun x off => by
    rw [at_]
    exact ite_eq_right (outside_iff.mp off _ (.tail _ (.head _)))
  have page : PageFields ⟨fun _ => True, m'⟩ (u 0) 0x0f001000#64 P.genesis.hash := by
    rw [u0]
    refine holds_page (a := 0x0f001000) ⟨by rw [total]; omega, fun j lt => ⟨trivial, ?_⟩⟩
      (by decide)
    rw [total] at lt
    have here : (BitVec.ofNat 64 (base + 240 + j) - (u 0 + 240#64)).toNat = j := by
      rw [u0]
      bv_omega
    rw [at_]
    dsimp only
    rw [here, ite_eq_left lt, List.getD_eq_getElem]
  have far : Away (u 4 + 8#64, 24) [(u 0 + 240#64, 192)] := ready.separate.1
  have link : Away (u 4, 8) [(u 0 + 240#64, 192)] := fun s mem =>
    ready.clear s (.tail _ mem)
  have off : ∀ s ∈ [(u 0 + 256#64, 16), (u 0 + 304#64, 8)], Off simple.base s := by
    refine List.forall_mem_cons.mpr ⟨fun x hit => .inl ?_, List.forall_mem_singleton.mpr
      fun x hit => .inl ?_⟩
    · have hit : (x - (u 0 + 256#64)).toNat < 16 := hit
      change x.toNat < 0x20000000
      bv_omega
    · have hit : (x - (u 0 + 304#64)).toNat < 8 := hit
      change x.toNat < 0x20000000
      bv_omega
  have away : ∀ s ∈ acceptRanges u (u 0 + 256#64) (u 0 + 320#64) (u 0 + 424#64) 1,
      Away s [(u 0 + 256#64, 16), (u 0 + 304#64, 8)] := by
    delta acceptRanges
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region, by region, by region, by region, by region⟩
  obtain ⟨start, e⟩ := ready.prepared
    (l' := [(u 0 + 352#64, 16), (u 0 + 368#64, 48), (u 0 + 416#64, 8)]) writes
    (by delta acceptRanges; region) (by rw [List.append_nil]; region)
    (by
      delta acceptRanges
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append]
      all_goals region) (by region) off away
  have able : ∀ s ∈ [(u 0 + 352#64, 16), (u 0 + 368#64, 48), (u 0 + 416#64, 8)],
      Able simple.base (S.keep m' [(u 0 + 256#64, 16), (u 0 + 304#64, 8)]) s := by
    have one := ready.able _ (.tail _ (.head _))
    refine List.forall_mem_cons.mpr ⟨(one.part (by region)).keep (by region),
      List.forall_mem_cons.mpr ⟨(one.part (by region)).keep (by region),
        List.forall_mem_singleton.mpr ((one.part (by region)).keep (by region))⟩⟩
  have clear : ∀ s ∈ [(u 0 + 352#64, 16), (u 0 + 368#64, 48), (u 0 + 416#64, 8)],
      Away s [(u 4, 8)] := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region, by region⟩
  have code : AcceptCode simple m' := call.code.frozen fun x fixed =>
    writes x (outside_iff.mpr fun s mem hit => fixed (ready.able s mem x hit).1)
  have object := object.more e
  have own16 : Within (S.keep m' [(u 0 + 256#64, 16), (u 0 + 304#64, 8)]).I (u 0 + 256#64, 16) :=
    keep_within (.head _)
  have own8 : Within (S.keep m' [(u 0 + 256#64, 16), (u 0 + 304#64, 8)]).I (u 0 + 304#64, 8) :=
    keep_within (.tail _ (.head _))
  have start_ : (S.keep m' [(u 0 + 256#64, 16), (u 0 + 304#64, 8)]).start = m' := rfl
  generalize S.keep m' [(u 0 + 256#64, 16), (u 0 + 304#64, 8)] = S' at *
  have given := choice_given (at_ := u0) (now := now) call e params versions object usable soon
    (by omega) (by omega) (by omega) own16 (start_ ▸ page.table)
  have store := genesis_headers page (e.chain chain) (e.within (node.part (by region))) start_ own8
    (genesisTree_tree valid fixed) (by omega) (by omega) (by omega)
  have result := leads_headerChoice (f := f) (fs := fs) simple_runtime simple_bigLibrary
    simple_bigArithmetic simple_sortLibrary simple_hashLibrary simple_blockLibrary
    simple_sliceCopy simple_indexLibrary (s := genesisStore m' (u 0)) (skip := skip)
    (cost := 85 * simple.fee) code start able clear call.spill given (u3 ▸ header_more e head)
    store (genesisTree_choice fun _ mem => Finset.notMem_empty _ mem) page.zeros.1 page.zeros.2
    some bounds (by rw [u1]; decide) (by rw [u7]; cases skip <;> rfl) (n := 1)
    (fun _ => genesisTree_length) (by decide)
    (show 84 * 0x10000 + 1264 + (48 + 48) + 16 * (1 + 1009) ≤ 85 * 0x10000 by decide)
    fun known => absurd
      ((genesisTree_cases P h.hash).elim And.left fun no => absurd no.2 known) new
  refine ⟨simple, indexMaps, S', u, m', _, _, _, u3 ▸ header_more e head, u1, u7, store,
    result.mono fun t back => { back with out := ?_ }⟩
  obtain ⟨N, s', T', H', after, choice, outcome, _⟩ := back.out
  exact ⟨N, s', T', H', after, choice, outcome⟩

end BtcLean.Impl.ISA.X86.Chain.Model
