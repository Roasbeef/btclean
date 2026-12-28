import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsDifficulty
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsHeader

/-!
  # btcd's contextual header check runs in the simple program

  The BlockChain has no checkpoints. The program may write its two fields for
  the last checkpoint, so they lie behind the inputs.

  Checked claims:
  * `runs_headerContext`: CheckBlockHeaderContext returns for each header, each
    chain with up to 4000 blocks, each network and all flags. So its theorem
    says something.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Go Wide

variable {S : Given} {P : HeaderChainParams} {h h' : BlockHeader} {l : List BlockHeader}

/-- A chain, a header, the parameters of a network and a BlockChain in memory.
The last two fields of the BlockChain follow these bytes. -/
def contextBytes (l : List BlockHeader) (h : BlockHeader) (P : HeaderChainParams) :
    List (BitVec 8) :=
  let c := 0x0f001000 + (256 * l.length + 128)
  (chainBytes 0x0f001000 l ++ headerBytes (0x0f001000 + 256 * l.length) h) ++
    (paramsBytes c P.pow P.version ++ (objectBytes c P.pow ++ le 112 0))

/-- The offset of the BlockChain. -/
def objectOffset (l : List BlockHeader) (p : PowParams) : Nat :=
  256 * l.length + 352 + 8 * digits p.powLimit

/-- The number of the bytes. -/
theorem contextBytes_length (few : l.length ≤ 4000) :
    (contextBytes l h P).length = objectOffset l P.pow + 240 := by
  simp only [contextBytes, objectOffset, List.length_append, headerBytes_length,
    paramsBytes_length, objectBytes_length, le_length,
    chainBytes_length (show l.length ≤ 4096 by omega)]
  omega

/-- They are small. -/
theorem objectOffset_le (few : l.length ≤ 4000) (limit : P.pow.powLimit ≤ 2 ^ 256) :
    objectOffset l P.pow + 240 ≤ 0x100000 := by
  have words : Nat.size P.pow.powLimit ≤ 257 := (Nat.size_le_size limit).trans_eq Nat.size_pow
  rw [objectOffset, digits]
  omega

/-- The bytes give all of these objects. The BlockChain has no checkpoints. -/
theorem Holds.context (at_ : Holds S 0x0f001000 (contextBytes (h' :: l) h P))
    (few : l.length < 4000) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) :
    HeaderAt simple S (BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1))) h ∧
      CtxAt simple S nodeTable (BitVec.ofNat 64 (0x0f001000 + 256 * l.length)) (h' :: l) ∧
      ∃ a : Word, a = BitVec.ofNat 64 (0x0f001000 + objectOffset (h' :: l) P.pow) ∧
        NetworkAt simple S a P.pow ∧
        VersionsAt S (readLE S.start (a + 48#64) 8) P.version ∧
        Shown simple.p.readable 8 (a + 8#64, 8) ∧ Within S.I (a + 8#64, 8) ∧
        readLE S.start (a + 8#64) 8 = 0#64 := by
  have few' : (h' :: l).length ≤ 4096 := by
    rw [List.length_cons]
    omega
  have room := at_.1
  rw [contextBytes_length (by rw [List.length_cons]; omega)] at room
  have chain := at_.left.left.chain (serve := fun pc => (table.lookup pc).getD id) (by decide)
    (by decide) few'
  have head := at_.left.right
  have params := at_.right.left
  have object := at_.right.right.left
  rw [chainBytes_length few', List.length_cons] at head
  simp only [List.length_append, chainBytes_length few', headerBytes_length, paramsBytes_length,
    List.length_cons] at params object
  rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel] at chain
  have eq : 0x0f001000 + (256 * (l.length + 1) + 128) + (224 + 8 * digits P.pow.powLimit) =
      0x0f001000 + objectOffset (h' :: l) P.pow := by
    rw [objectOffset, List.length_cons]
    omega
  rw [eq] at object
  have net := object.object (serve := fun pc => (table.lookup pc).getD id)
    (by rw [objectOffset]; omega) (by omega) usable.small usable.some
    (params.params (by omega) usable.limit usable.small usable.long usable.some)
  have link := object.right.left.number (by decide) (by omega)
  have zeros : Holds S (0x0f001000 + objectOffset (h' :: l) P.pow)
      (le 8 0 ++ (le 8 0 ++ le 32 0)) := object.left
  have none := zeros.right.left
  rw [le_length] at link none
  refine ⟨head.header (by omega), ⟨chain, (ite_eq_right (by cases ·)).symm⟩, _, rfl, net,
    ?_, ?_, ?_, ?_⟩
  all_goals rw [← BitVec.ofNat_add]
  · rw [link]
    exact params.versions small
  · exact none.shown (by rw [objectOffset]; omega) (by simp)
  · exact none.within (by simp)
  · exact none.number (by decide) (by decide)

/-- CheckBlockHeaderContext returns in this program. -/
theorem runs_headerContext (P : HeaderChainParams) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) (h h' : BlockHeader) (l : List BlockHeader)
    (few : l.length < 4000) (fast skip : Bool) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      HeaderAt G S (r 10) h ∧ CtxAt G S (r 11) (r 12) (h' :: l) ∧ r 13 = flagWord fast ∧
      NetworkAt G S (r 15) P.pow ∧ r 16 = flagWord skip ∧
      Leads G.p G.lib ⟨btcdRV64HeaderContextBase, r, m⟩
        (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)]
          (50 * G.fee + 1264) fun q heap =>
            ∃ e, ContextVerdict P fast skip (.onTop (h' :: l) h) true (· = .none) e ∧
              RuleVerdict G m heap q e) := by
  have few' : (h' :: l).length ≤ 4000 := by
    rw [List.length_cons]
    omega
  have size := contextBytes_length (h := h) (P := P) few'
  have fits := objectOffset_le (P := P) few' usable.limit
  obtain ⟨S, r, m, args, call⟩ := exists_call (contextBytes (h' :: l) h P) (by omega)
    (fun k => if k = 10 then BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1)) else
      if k = 11 then nodeTable else
      if k = 12 then BitVec.ofNat 64 (0x0f001000 + 256 * l.length) else
      if k = 13 then flagWord fast else if k = 14 then chainTable else
      if k = 15 then BitVec.ofNat 64 (0x0f001000 + objectOffset (h' :: l) P.pow) else
        flagWord skip)
    (spill := 56) (depth := 496 + 312) (calls := 51) (by decide) (by decide) (by decide)
  have get (i : Nat) (lt : 10 ≤ i) (le : i ≤ 17) := args i (by omega) (by omega) (by omega)
  have r10 := get 10 (by decide) (by decide)
  have r11 := get 11 (by decide) (by decide)
  have r12 := get 12 (by decide) (by decide)
  have r13 := get 13 (by decide) (by decide)
  have r14 := get 14 (by decide) (by decide)
  have r15 := get 15 (by decide) (by decide)
  have r16 := get 16 (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at r10 r11 r12 r13 r14 r15 r16
  obtain ⟨head, chain, a, at_, net, versions, shown, own, none⟩ :=
    call.holds.context few usable small
  rw [← r15] at at_
  subst at_
  rw [← r10] at head
  rw [← r11, ← r12] at chain
  have ready := call.behind 16 (by decide)
  have zero := call.zero
  have eq : BitVec.ofNat 64 (0x0f001000 + (contextBytes (h' :: l) h P).length) =
      r 15 + 240#64 := by
    rw [r15, size, ← Nat.add_assoc, BitVec.ofNat_add]
  rw [eq] at ready zero
  have enough : 50 * simple.fee + 1264 ≤ 51 * simple.fee := by
    have : simple.fee = 0x10000 := rfl
    omega
  have clear (a : Word) (sub : ∀ x, Hits (a, 8) x → Hits (r 15 + 240#64, 0x1000) x) :
      readLE m a 8 = 0#64 :=
    (read_agree (m := fun _ => 0) fun x hit => zero x (sub x hit)).trans (by simp [readLE])
  have words := call.words (by rw [size, objectOffset]; omega) 16 (by decide)
  rw [eq] at words
  have checks : Checkpoints simple S (r 15) 0#64 0#64 (fun _ _ => true) (· = .none) :=
    checkpoints_none shown own none words
  have flags : r 13 &&& 1#64 = flagWord fast := by
    rw [r13]
    cases fast <;> rfl
  have result := leads_headerContext simple_runtime simple_bigLibrary simple_bigArithmetic
    simple_sortLibrary simple_hashLibrary call.jumps call.work call.header call.context
    call.checkpoint call.time call.types call.logTypes call.tables call.globals call.logger
    (ready.cheaper enough) call.spill head chain flags r14 net versions
    checks r16 (clear _ fun x hit => ?_) (clear _ fun x hit => ?_) some bounds valid fixed
  · exact ⟨simple, S, r, m, head, chain, r13, net, r16, result⟩
  · have hit : (x - (r 15 + 240#64)).toNat < 8 := hit
    exact show (x - (r 15 + 240#64)).toNat < 0x1000 by omega
  · have hit : (x - (r 15 + 248#64)).toNat < 8 := hit
    change (x - (r 15 + 240#64)).toNat < 0x1000
    bv_omega

end BtcLean.Impl.ISA.RV64.Chain.Model
