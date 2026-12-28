import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContext
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsCheckWitness
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsDifficulty

/-!
  # The assumptions about btcd's checkBlockContext can hold

  The memory has a chain, a network without checkpoints and a block with its btcutil.Tx
  structures. Every deployment is active in this program.

  Checked claims:
  * `runs_blockContext`: checkBlockContext returns its verdict in a program that meets all
    assumptions at once, for each chain, each network and each block of moderate size that
    starts with a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Consensus
open Go Wide

variable {S : Given} {P : HeaderChainParams} {h' : BlockHeader} {l : List BlockHeader} {a : Nat}

/-- A chain, the parameters of a network and a BlockChain at `a`. The last two fields of the
BlockChain follow these bytes. -/
def chainPart (a : Nat) (l : List BlockHeader) (P : HeaderChainParams) : List (BitVec 8) :=
  chainBytes a l ++ (paramsBytes (a + 256 * l.length) P.pow P.version ++
    (objectBytes (a + 256 * l.length) P.pow ++ le 112 0))

/-- The offset of the BlockChain. -/
def behindChain (l : List BlockHeader) (p : PowParams) : Nat :=
  256 * l.length + (224 + 8 * digits p.powLimit)

/-- The number of the bytes. -/
theorem chainPart_length (few : l.length ≤ 4000) :
    (chainPart a l P).length = behindChain l P.pow + 240 := by
  simp only [chainPart, behindChain, List.length_append, paramsBytes_length, objectBytes_length,
    le_length, chainBytes_length (show l.length ≤ 4096 by omega)]
  omega

/-- The bytes give all of these objects. The BlockChain has no checkpoints, and its network
has no signet challenge. -/
theorem Holds.chainPart (at_ : Holds S a (chainPart a (h' :: l) P)) (even : a % 8 = 0)
    (pos : 0 < a) (few : l.length < 4000) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) :
    CtxAt simple S nodeTable (BitVec.ofNat 64 (a + 256 * l.length)) (h' :: l) ∧
      ∃ o : Word, o = BitVec.ofNat 64 (a + behindChain (h' :: l) P.pow) ∧
        NetworkAt simple S o P.pow ∧
        VersionsAt S (readLE S.start (o + 48#64) 8) P.version ∧
        Shown simple.p.readable 8 (o + 8#64, 8) ∧ Within S.I (o + 8#64, 8) ∧
        readLE S.start (o + 8#64) 8 = 0#64 ∧ Unsigned simple S o := by
  have few' : (h' :: l).length ≤ 4096 := by
    rw [List.length_cons]
    omega
  have room := at_.1
  rw [chainPart_length (by rw [List.length_cons]; omega)] at room
  have chain := at_.left.chain (serve := fun pc => (table.lookup pc).getD id) even pos few'
  have params := at_.right.left
  have object := at_.right.right.left
  simp only [chainBytes_length few', paramsBytes_length] at params object
  rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel] at chain
  rw [Nat.add_assoc a, ← behindChain] at object
  have offset : behindChain (h' :: l) P.pow =
      256 * (l.length + 1) + (224 + 8 * digits P.pow.powLimit) := by
    rw [behindChain, List.length_cons]
  rw [List.length_cons] at params object
  have net := object.object (serve := fun pc => (table.lookup pc).getD id)
    (by omega) (by omega) usable.small usable.some
    (params.params (by omega) usable.limit usable.small usable.long usable.some)
  have link := object.right.left.number (by decide) (by omega)
  have zeros : Holds S (a + behindChain (h' :: l) P.pow)
      (le 8 0 ++ (le 8 0 ++ le 32 0)) := object.left
  have none := zeros.right.left
  rw [le_length] at link none
  have head : Holds S (a + 256 * (l.length + 1)) (le 80 0 ++ (le 8 0 ++ le 16 0)) := by
    have : le 104 0 = le 80 0 ++ (le 8 0 ++ le 16 0) := by decide
    rw [← this]
    exact params.left
  have challenge := head.right.left
  rw [le_length] at challenge
  have at_challenge : readLE S.start (BitVec.ofNat 64 (a + behindChain (h' :: l) P.pow) + 48#64) 8
      + 80#64 = BitVec.ofNat 64 (a + 256 * (l.length + 1) + 80) := by
    rw [← BitVec.ofNat_add, link, ← BitVec.ofNat_add]
  refine ⟨⟨chain, (ite_eq_right (by cases ·)).symm⟩, _, rfl, net, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [at_challenge]
    exact challenge.shown (by omega) (by simp)
  · rw [at_challenge]
    exact challenge.within (by simp)
  · rw [at_challenge]
    exact challenge.number (by decide) (by decide)
  all_goals rw [← BitVec.ofNat_add]
  · rw [link]
    exact params.versions small
  · exact none.shown (by omega) (by simp)
  · exact none.within (by simp)
  · exact none.number (by decide) (by decide)

/-- The other inputs start at a multiple of eight. -/
theorem restAt_even (limit : Nat) (b : BtcLean.Block) : restAt limit b % 8 = 0 := by
  have one : (b.header.prevBlockHash.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.prevBlockHash.2
  have two : (b.header.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.merkleRoot.2
  have big := bigBytes_length 0x0f001068 limit
  have txs := pointers_even txBytes_even b.txs.val (msgAt limit b + 128)
  have stored : (raws (rawsAt limit b) b.txs.val).length % 8 = 0 :=
    bodies_even (fun _ tx => padded_even _) b.txs.val _
  have body : (blockBytes (msgAt limit b) b).length =
      128 + (pointers txBytes (msgAt limit b + 128) b.txs.val).length := by
    simp only [blockBytes, List.length_append, le_length, sliceBytes_length, one, two]
    omega
  have msg : msgAt limit b = linksAt limit + 8 * b.txs.val.length := rfl
  have links : linksAt limit = 0x0f001068 + (bigBytes 0x0f001068 limit).length := rfl
  have raw : rawsAt limit b = msgAt limit b + (blockBytes (msgAt limit b) b).length := rfl
  rw [restAt]
  omega

/-- checkBlockContext returns in this program. So its theorem says something. -/
theorem runs_blockContext (P : HeaderChainParams) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) (h' : BlockHeader) (l : List BlockHeader)
    (few : l.length < 4000) (fast : Bool) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact)
    {csv segwit : Nat} (one : csv ≤ l.length + 1) (two : segwit ≤ l.length + 1)
    (b : BtcLean.Block) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (count : b.txs.val.length ≤ 50) (size : b.size ≤ 0x100000)
    (fits : (boxedInput 0 b (chainPart (restAt 0 b) (h' :: l) P)).length ≤ 0x100000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List Word),
      NetworkAt G S (r 10) P.pow ∧ BlockBoxAt G S (r 11) b ∧
      CtxAt G S nodeTable (r 12) (h' :: l) ∧ r 13 = flagWord fast ∧
      Leads G.p G.lib ⟨btcdRV64BlockContextBase, r, m⟩
        (Returned G ⟨btcdRV64BlockContextBase, r, m⟩
          ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs) (contextCost G b.txs.val)
            fun q heap => BlockContextOutcome
              (ContextVerdict P fast false (.onTop (h' :: l) b.header) true (· = .none))
              (ContextRules fast b (l.length + 1)
                (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
                P.version.bip34Height segwit)
              (∃ new, NewCaches G m [] bs b.txs.val new heap) (q 10)) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  have few' : (h' :: l).length ≤ 4000 := by
    rw [List.length_cons]
    omega
  have cheap : contextCost simple b.txs.val ≤ 0x8000000 := by
    have := witnessCost_le count sum
    have fee : simple.fee = 0x10000 := rfl
    rw [contextCost, contextBodyCost, fee]
    omega
  generalize start : restAt 0 b = a at fits
  have even : a % 8 = 0 := start ▸ restAt_even 0 b
  have pos : 0 < a := by
    rw [← start, restAt, rawsAt, msgAt, linksAt]
    omega
  have length := chainPart_length (a := a) (P := P) few'
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed b 0 (by decide) (chainPart a (h' :: l) P)
    (by omega) fits (fun k => if k = 10 then BitVec.ofNat 64 (a + behindChain (h' :: l) P.pow) else
      if k = 11 then 0x0f001000#64 else if k = 12 then BitVec.ofNat 64 (a + 256 * l.length) else
        flagWord fast) (spill := 32) (depth := 808 + 208) (by decide) (by decide) cheap
  have get (i : Nat) (lt : 10 ≤ i) (le : i ≤ 13) := args i (by omega) (by omega) (by omega)
  have r10 := get 10 (by decide) (by decide)
  have r11 := get 11 (by decide) (by decide)
  have r12 := get 12 (by decide) (by decide)
  have r13 := get 13 (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at r10 r11 r12 r13
  have rest := call.rest
  rw [start] at rest
  obtain ⟨chain, o, at_, net, versions, shown, own, none, unsigned⟩ :=
    rest.chainPart even pos few usable small
  rw [← r10] at at_
  subst at_
  rw [← r12] at chain
  have box := call.box
  have links := call.links
  rw [← r11] at box links
  have eq : BitVec.ofNat 64 (restAt 0 b + (chainPart a (h' :: l) P).length) = r 10 + 240#64 := by
    rw [start, length, r10, ← Nat.add_assoc, BitVec.ofNat_add]
  have ready := call.behind 16 (by decide)
  have zero := call.zero
  have words := call.words (by rw [start, length, behindChain]; omega) 16 (by decide)
  rw [eq] at ready zero words
  have clear (x : Word) (sub : ∀ y, Hits (x, 8) y → Hits (r 10 + 240#64, 0x1000) y) :
      readLE S.start x 8 = 0#64 :=
    (read_agree (m := fun _ => 0) fun y hit => zero y (sub y hit)).trans (by simp [readLE])
  have checks : Checkpoints simple S (r 10) 0#64 0#64 (fun _ _ => true) (· = .none) :=
    checkpoints_none shown own none words
  have flags : r 13 &&& 1#64 = flagWord fast := by
    rw [r13]
    cases fast <;> rfl
  have result := leads_blockContext call.contextLibs call.contextCode call.logger
    (simple_deployment one) (simple_deployment two) ready call.args box links (by omega) call.caches
    txs base call.null chain flags net unsigned versions checks (clear _ fun x hit => ?_)
    (clear _ fun x hit => ?_) some bounds valid fixed
  · exact ⟨simple, S, r, S.start, bs, net, box, chain, r13, result⟩
  · have hit : (x - (r 10 + 240#64)).toNat < 8 := hit
    exact show (x - (r 10 + 240#64)).toNat < 0x1000 by omega
  · have hit : (x - (r 10 + 248#64)).toNat < 8 := hit
    change (x - (r 10 + 240#64)).toNat < 0x1000
    bv_omega

end BtcLean.Impl.ISA.RV64.Chain.Model
