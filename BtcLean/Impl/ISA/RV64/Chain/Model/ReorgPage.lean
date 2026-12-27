import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Model.Nodes
import BtcLean.Impl.ISA.RV64.Chain.Model.Saving

/-!
  # A page with two block chains

  The genesis block `g` has the children `x` and `y`, and `y` has the child `z`. So
  btcd has to detach `x` when it changes to the chain with `z`. The page has the four
  nodes, the BlockChain, the block index, and the view of the chain with `x`.

  Checked claims:
  * `Holds.reorg`: the bytes of the page have these objects.
  * `Holds.tables`: the BlockChain and the index have a database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The two chains. -/
structure TwoChains where
  /-- The genesis block. -/
  g : BlockHeader
  /-- The last block of the main chain. -/
  x : BlockHeader
  /-- The first block of the other chain. -/
  y : BlockHeader
  /-- Its last block. -/
  z : BlockHeader
  /-- The status of `y`. -/
  sy : Nat
  /-- The status of `z`. -/
  sz : Nat
  /-- The table of the methods of the database. -/
  db : Nat := 0

/-- The page at the address 0x0f001000. -/
def reorgBytes (c : TwoChains) : List (BitVec 8) :=
  (nodeHead 0x0f001000 0 0 0 c.g ++ (le 8 0 ++ nodeWork 0x0f001000 (chainWork [c.g]))) ++
  ((nodeHead 0x0f001100 0x0f001000 0 1 c.y ++
    (le 1 c.sy ++ (le 7 0 ++ nodeWork 0x0f001100 (chainWork [c.y, c.g])))) ++
  ((nodeHead 0x0f001200 0x0f001100 0 2 c.z ++
    (le 1 c.sz ++ (le 7 0 ++ nodeWork 0x0f001200 (chainWork [c.z, c.y, c.g])))) ++
  ((nodeHead 0x0f001300 0x0f001000 0 1 c.x ++
    (le 8 0 ++ nodeWork 0x0f001300 (chainWork [c.x, c.g]))) ++
  (le 32 0 ++ (le 8 c.db ++ (le 120 0 ++ (le 8 0x0f0014b0 ++ (le 8 0x0f0014f0 ++ (le 8 c.db ++
    (le 16 0 ++ (le 4 0 ++ (le 12 0 ++ (le 4 0 ++ (le 4 0 ++ (le 8 0 ++ (le 8 0x0f001520 ++
      (le 4 0 ++ (le 4 0 ++ (le 8 0x0f001510 ++ (le 8 2 ++ (le 8 2 ++ (le 8 0x0f001000 ++
        (le 8 0x0f001300 ++ le 8 0)))))))))))))))))))))))

/-- Its size. -/
theorem reorgBytes_length (c : TwoChains) : (reorgBytes c).length = 1320 := by
  simp only [reorgBytes, List.length_append, nodeHead_length, le_length,
    nodeWork_length (l := [c.g]) (show 1 ≤ 4096 by decide),
    nodeWork_length (l := [c.y, c.g]) (show 2 ≤ 4096 by decide),
    nodeWork_length (l := [c.z, c.y, c.g]) (show 3 ≤ 4096 by decide),
    nodeWork_length (l := [c.x, c.g]) (show 2 ≤ 4096 by decide)]

/-- The parts that no function changes. -/
def reorgInputs : List (Word × Nat) :=
  [(0x0f001000#64, 112), (0x0f001078#64, 136), (0x0f001100#64, 112), (0x0f001178#64, 136),
    (0x0f001200#64, 112), (0x0f001278#64, 136), (0x0f001300#64, 112), (0x0f001378#64, 136),
    (0x0f0014a0#64, 16)]

/-- Bytes in memory become inputs. -/
theorem Holds.keep {S : Given} {m : Memory} {K : List (Word × Nat)} {a : Nat} {l : List (BitVec 8)}
    (h : Holds ⟨fun _ => True, m⟩ a l) (mem : (BitVec.ofNat 64 a, l.length) ∈ K) :
    Holds (S.keep m K) a l := by
  refine ⟨h.1, fun j lt => ⟨.inr ⟨_, mem, ?_⟩, (h.2 j lt).2⟩⟩
  rw [BitVec.ofNat_add]
  exact hits_offset lt

variable {S : Given} {m : Memory} {c : TwoChains}
  {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

/-- The page has the two chains, the BlockChain, the index and the view. -/
theorem Holds.reorg (S : Given) (at_ : Holds ⟨fun _ => True, m⟩ 0x0f001000 (reorgBytes c))
    (small : c.sy < 256 ∧ c.sz < 256) :
    ChainAt (program serve) (S.keep m reorgInputs) 0x0f001200#64 [c.z, c.y, c.g] ∧
      ChainAt (program serve) (S.keep m reorgInputs) 0x0f001300#64 [c.x, c.g] ∧
      readLE m 0x0f001170#64 1 = BitVec.ofNat 64 c.sy ∧
      readLE m 0x0f001270#64 1 = BitVec.ofNat 64 c.sz ∧
      (readLE m 0x0f0014a0#64 8 = 0x0f0014b0#64 ∧ readLE m 0x0f0014a8#64 8 = 0x0f0014f0#64) ∧
      (readLE m 0x0f0014c8#64 4 = 0#64 ∧ readLE m 0x0f0014d8#64 4 = 0#64 ∧
        readLE m 0x0f0014dc#64 4 = 0#64) ∧
      readLE m 0x0f0014e8#64 8 = 0x0f001520#64 ∧ readLE m 0x0f0014f0#64 4 = 0#64 ∧
      (readLE m 0x0f0014f8#64 8 = 0x0f001510#64 ∧ readLE m 0x0f001500#64 8 = 2#64 ∧
        readLE m 0x0f001508#64 8 = 2#64) ∧
      (readLE m 0x0f001510#64 8 = 0x0f001000#64 ∧ readLE m 0x0f001518#64 8 = 0x0f001300#64) ∧
      readLE m 0x0f001520#64 8 = 0#64 ∧
      (readLE m 0x0f001200#64 8 = 0x0f001100#64 ∧ readLE m 0x0f001100#64 8 = 0x0f001000#64 ∧
        readLE m 0x0f001300#64 8 = 0x0f001000#64) := by
  have size₁ : (nodeWork 0x0f001000 (chainWork [c.g])).length = 136 :=
    nodeWork_length (l := [c.g]) (by simp)
  have size₂ : (nodeWork 0x0f001100 (chainWork [c.y, c.g])).length = 136 :=
    nodeWork_length (l := [c.y, c.g]) (by simp)
  have size₃ : (nodeWork 0x0f001200 (chainWork [c.z, c.y, c.g])).length = 136 :=
    nodeWork_length (l := [c.z, c.y, c.g]) (by simp)
  have size₄ : (nodeWork 0x0f001300 (chainWork [c.x, c.g])).length = 136 :=
    nodeWork_length (l := [c.x, c.g]) (by simp)
  have y := at_.right
  have z := y.right
  have x := z.right
  have h0 := x.right
  have h1 := h0.right.right.right
  have h2 := h1.right
  have h3 := h2.right.right.right
  have h4 := h3.right.right
  have h5 := h4.right
  have h6 := h5.right.right
  have h7 := h6.right
  have h8 := h7.right.right
  have h9 := h8.right
  have h10 := h9.right
  have h11 := h10.right
  have h12 := h11.right
  have h13 := h12.right
  have wg := at_.left.right.right
  have sy := y.left.right
  have wy := sy.right.right
  have sz := z.left.right
  have wz := sz.right.right
  have wx := x.left.right.right
  simp only [List.length_append, nodeHead_length, le_length, size₁, size₂, size₃, size₄,
    Nat.reduceAdd]
    at y z x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 wg sy wy sz wz wx
  have g : ChainAt (program serve) (S.keep m reorgInputs) 0x0f001000#64 [c.g] :=
    Holds.node (l := []) (at_.left.left.keep (by rw [nodeHead_length]; simp [reorgInputs]))
      (wg.keep (by rw [size₁]; simp [reorgInputs])) (by decide) (by decide) (by simp) (by decide)
      rfl (.inl rfl)
  have y' : ChainAt (program serve) (S.keep m reorgInputs) 0x0f001100#64 [c.y, c.g] :=
    Holds.node (l := [c.g]) (y.left.left.keep (by rw [nodeHead_length]; simp [reorgInputs]))
      (wy.keep (by rw [size₂]; simp [reorgInputs])) (by decide) (by decide) (by simp) (by decide)
      g (.inl rfl)
  refine ⟨Holds.node (l := [c.y, c.g]) (z.left.left.keep (by rw [nodeHead_length]; simp
      [reorgInputs])) (wz.keep (by rw [size₃]; simp [reorgInputs])) (by decide) (by decide)
      (by simp) (by decide) y' (.inl rfl),
    Holds.node (l := [c.g]) (x.left.left.keep (by rw [nodeHead_length]; simp [reorgInputs]))
      (wx.keep (by rw [size₄]; simp [reorgInputs])) (by decide) (by decide) (by simp) (by decide)
      g (.inl rfl),
    sy.left.number (by decide) (by omega), sz.left.number (by decide) (by omega),
    ⟨h1.left.number (by decide) (by decide), h2.left.number (by decide) (by decide)⟩,
    ⟨h3.left.number (by decide) (by decide), h4.left.number (by decide) (by decide),
      h5.left.number (by decide) (by decide)⟩,
    h6.left.number (by decide) (by decide), h7.left.number (by decide) (by decide),
    ⟨h8.left.number (by decide) (by decide), h9.left.number (by decide) (by decide),
      h10.left.number (by decide) (by decide)⟩,
    ⟨h11.left.number (by decide) (by decide), h12.left.number (by decide) (by decide)⟩,
    h13.number (by decide) (by decide), z.left.left.left.number (by decide) (by decide),
    y.left.left.left.number (by decide) (by decide),
    x.left.left.left.number (by decide) (by decide)⟩

/-- The BlockChain and the index have the table of the methods of the database. The status of
`g` and `x` is zero. -/
theorem Holds.tables (at_ : Holds ⟨fun _ => True, m⟩ 0x0f001000 (reorgBytes c))
    (small : c.db < 2 ^ 64) : readLE m 0x0f001420#64 8 = BitVec.ofNat 64 c.db ∧
      readLE m 0x0f0014b0#64 8 = BitVec.ofNat 64 c.db ∧
      readLE m 0x0f001070#64 1 = 0#64 ∧ readLE m 0x0f001370#64 1 = 0#64 := by
  have size₁ : (nodeWork 0x0f001000 (chainWork [c.g])).length = 136 :=
    nodeWork_length (l := [c.g]) (by simp)
  have size₂ : (nodeWork 0x0f001100 (chainWork [c.y, c.g])).length = 136 :=
    nodeWork_length (l := [c.y, c.g]) (by simp)
  have size₃ : (nodeWork 0x0f001200 (chainWork [c.z, c.y, c.g])).length = 136 :=
    nodeWork_length (l := [c.z, c.y, c.g]) (by simp)
  have size₄ : (nodeWork 0x0f001300 (chainWork [c.x, c.g])).length = 136 :=
    nodeWork_length (l := [c.x, c.g]) (by simp)
  have one := at_.right.right.right.right.right
  have two := one.right.right.right.right
  have three := at_.left.right.left
  have four := at_.right.right.right.left.right.left
  simp only [List.length_append, nodeHead_length, le_length, size₁, size₂, size₃, size₄,
    Nat.reduceAdd] at one two three four
  exact ⟨one.left.number (by decide) (by omega), two.left.number (by decide) (by omega),
    Holds.number (n := 1) (Holds.left (l' := le 7 0) three) (by decide) (by decide),
    Holds.number (n := 1) (Holds.left (l' := le 7 0) four) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
