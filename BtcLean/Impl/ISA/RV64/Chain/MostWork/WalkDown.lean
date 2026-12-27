import BtcLean.Impl.ISA.RV64.Chain.MostWork.KnownBlocks
import BtcLean.Impl.ISA.RV64.Chain.MostWork.PathDown
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The walk from a candidate down to the active chain in Core on RV64

  Checked claims:
  * `leads_walkDown`: the walk ends at the active chain if the node can follow the candidate.
    Otherwise it ends at the first failed entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat}
  {K : ChainPlace} {V : ChainView} {e z : Word} {m : Memory} {r u : Nat → Word}

/-- The signed form of a small number with 32 bits is the number. -/
private theorem narrow {i : Nat} (small : i < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
  have low : BitVec.ofNat 64 i < 2147483648#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 i = w at *
  bv_decide

/-- The number of entries in an array of pointers. -/
private theorem array_size {a : Word} {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.sshiftRight
      (a + BitVec.ofNat 64 (8 * n) - a) 3)) = BitVec.ofNat 64 n := by
  have low : BitVec.ofNat 64 n < 2147483648#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

/-- The number is not negative in this form. -/
private theorem narrow_int {i : Nat} (small : i < 2 ^ 31) : (BitVec.ofNat 64 i).toInt = i := by
  have value : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

/-- A number with 32 bits is small if its signed form is not negative. -/
private theorem narrow_up {i : Nat} (low : i < 2 ^ 32)
    (up : 0 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))).toInt) :
    i < 2 ^ 31 := by
  have value : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    omega
  have upper : BitVec.ofNat 64 i < 4294967296#64 := by
    rw [BitVec.lt_def, value]
    exact low
  have sign : (0#64).sle (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))) := by
    rw [BitVec.sle_eq_decide]
    exact decide_eq_true up
  rw [← value]
  generalize BitVec.ofNat 64 i = w at *
  have : w < 2147483648#64 := by bv_decide
  exact this

/-- The registers that the test does not change. -/
local notation "quiet" => [1, 2, 3, 4, 8, 9, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The end of the test. The program goes on at +274 if the entry is in the active chain. -/
private def Tested (K : ChainPlace) (V : ChainView) (e : Word) (u : Nat → Word) (m : Memory)
    (s : State) : Prop :=
  s.mem = m ∧ Keeps quiet s.regs u ∧
    (s.pc = coreRV64FindMostWorkBase + 274#64 ∧ K.tree.Joined V.active e ∨
      s.pc = coreRV64FindMostWorkBase + 132#64 ∧ ¬K.tree.Joined V.active e)

set_option maxRecDepth 65536 in
/-- The test whether the entry `e` in S0 is in the active chain. -/
private theorem leads_joined (code : ChainCode p m) (known : KnownBlocks K.tree K.known)
    (here : SelectionAt p H S K V m) (mem : e ∈ K.known) (u8 : u 8 = e) (u26 : u 26 = K.state) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 162#64, u, m⟩ (Tested K V e u m) := by
  have code' := code.chain .findMostWork
  have entry := here.entries e mem
  have ⟨shown, _, prev, height, txs, status, _⟩ := entry
  have fields := here.fields
  have first := here.first
  have last := here.last
  have short := here.short
  have counted := known.counted e mem
  obtain ⟨i, low, tall⟩ : ∃ i, i < 2 ^ 32 ∧ K.tree.height e = BitVec.ofNat 64 i :=
    ⟨(K.tree.height e).toNat, height ▸ four_lt m _, by simp⟩
  have place (off : ¬i < V.active.length) : ¬K.tree.Joined V.active e := by
    rw [BlockTree.Joined, tall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getElem?_eq_none (Nat.not_lt.mp off)]
    simp
  rw [tall] at height
  have apart (v : Nat → Word) (kept : Keeps quiet v u) (off : ¬K.tree.Joined V.active e) :
      Leads p lib ⟨coreRV64FindMostWorkBase + 132#64, v, m⟩ (Tested K V e u m) :=
    .done ⟨rfl, kept, .inr ⟨rfl, off⟩⟩
  have rest (v : Nat → Word) (v8 : v 8 = e) (v14 : v 14 = BitVec.ofNat 64 i)
      (kept : Keeps quiet v u) (off : ¬K.tree.Joined V.active e) :
      Leads p lib ⟨coreRV64FindMostWorkBase + 126#64, v, m⟩ (Tested K V e u m) := by
    rv_run code' 132
    refine leads_branch (fun none => ?_) fun _ => apart _ (by rv_keeps) off
    have zero := counted.resolve_left (not_not_intro none)
    rw [tall] at zero
    rv_run code' 132
    rw [ite_eq_left zero]
    exact apart _ (by rv_keeps) off
  rv_run code' 96 168
  refine leads_branch (fun up => ?_) fun down => ?_
  · have small := narrow_up low up
    rv_run code' 126
    rw [array_size short, narrow small, narrow_int small, narrow_int short]
    refine leads_branch (fun behind => ?_) fun before => ?_
    · exact rest _ (by rv_fact) (by rv_fact) (by rv_keeps) (place (by omega))
    · have lt : i < V.active.length := by omega
      have item := here.items i _ (List.getElem?_eq_getElem lt)
      have cell : Shown p.readable 8 (V.array + BitVec.ofNat 64 (8 * i), 8) :=
        ⟨by
          have := here.array.aligned
          dsimp only at this ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega, here.array.read.field (8 * i) 8 (by omega)⟩
      rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i <<< 3 by
        rw [BitVec.ofNat_mul]
        generalize BitVec.ofNat 64 i = w
        bv_decide] at item cell
      rv_run code' 126 274
      have held : V.active[(K.tree.height e).toNat]? = some V.active[i] := by
        rw [tall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getElem?_eq_getElem lt]
      refine leads_branch (fun same => ?_) fun other => ?_
      · exact .done ⟨rfl, by dsimp only; rv_keeps, .inl ⟨rfl, held.trans (congrArg some same.symm)⟩⟩
      · have off : ¬K.tree.Joined V.active e := fun joined =>
          other (Option.some.inj (joined.symm.trans held))
        exact rest _ (by rv_fact) (by rv_fact) (by rv_keeps) off
  · have tall' : BitVec.ofNat 64 i ≠ 0#64 := by
      rintro zero
      rw [zero] at down
      exact down (by decide)
    rw [tall] at counted
    have real := counted.resolve_right tall'
    rv_run code' 132
    rw [ite_eq_right real]
    have large : ¬i < 2 ^ 31 := fun small => down (by
      rw [narrow small, narrow_int small]
      omega)
    exact apart _ (by rv_keeps) (place (by omega))

/-- The entries on the path are good, and they are not in the active chain. -/
def OnPath (K : ChainPlace) (V : ChainView) (z e : Word) : Prop :=
  e ∈ K.known ∧ e ≠ z ∧ ¬K.tree.Joined V.active e ∧ V.status e &&& 96#64 = 0#64

/-- The flags in the signed form of the status. -/
private theorem flags_low {x : Word} :
    BitVec.signExtend 64 (BitVec.setWidth 32 x) &&& 96#64 = x &&& 96#64 ∧
      BitVec.signExtend 64 (BitVec.setWidth 32 x) &&& 8#64 = x &&& 8#64 := by bv_decide

/-- The registers that the walk does not change. -/
local notation "calm" => [1, 2, 3, 4, 9, 18, 19, 20, 21, 22, 26, 27]

/-- The end of the walk: the node can follow the entry `e`, or S0 is the first failed entry. The
flag in A2 tells whether the walk has moved. -/
def WalkEnd (K : ChainPlace) (V : ChainView) (e : Word) (u : Nat → Word) (m : Memory)
    (s : State) : Prop :=
  s.mem = m ∧ Keeps calm s.regs u ∧
    (s.pc = coreRV64FindMostWorkBase + 274#64 ∧ Usable K.tree V.active V.status e ∨
      s.pc = coreRV64FindMostWorkBase + 210#64 ∧ ∃ z ∈ K.known, s.regs 8 = z ∧
        PathDown K.tree (OnPath K V z) z e ∧ ¬K.tree.Joined V.active z ∧
          V.status z &&& 96#64 ≠ 0#64 ∧ s.regs 25 ≠ 0#64 ∧
            (s.regs 12 = u 12 ∧ s.regs 24 = u 24 ∧ z = e ∨ s.regs 12 = 1#64 ∧ s.regs 24 = z))

set_option maxRecDepth 65536 in
/-- The walk starts at the entry in S0. -/
theorem leads_walkDown (code : ChainCode p m) (known : KnownBlocks K.tree K.known)
    (here : SelectionAt p H S K V m) (stored : ∀ e ∈ K.known, V.status e &&& 8#64 ≠ 0#64)
    (mem : e ∈ K.known) (u8 : u 8 = e) (u26 : u 26 = K.state) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 162#64, u, m⟩ (WalkEnd K V e u m) := by
  induction tall : (K.tree.height e).toNat using Nat.strong_induction_on generalizing e u with
  | _ n ih =>
    have code' := code.chain .findMostWork
    have entry := here.entries e mem
    have ⟨shown, _, prev, _, _, status, _⟩ := entry
    refine (leads_joined code known here mem u8 u26).bind ?_
    rintro ⟨_, v, _⟩ ⟨rfl, kept, ⟨rfl, on⟩ | ⟨rfl, off⟩⟩
    · exact .done ⟨rfl, by dsimp only at kept ⊢; rv_keeps, .inl ⟨rfl, .joined on⟩⟩
    dsimp only at kept here ⊢
    replace kept : Keeps quiet v u := kept
    have v8 : v 8 = e := by rv_fact
    have data := stored e mem
    rv_run code' 210 472
    rw [status, flags_low.1, flags_low.2]
    refine leads_branch (fun clean => ?_) fun failed => ?_
    · rv_run code' 472
      rw [ite_eq_right data]
      rv_run code' 162 274
      rw [prev]
      have sound : Sound V.status e := ⟨clean, data⟩
      refine leads_branch (fun top => ?_) fun more => ?_
      · exact .done ⟨rfl, by dsimp only; rv_keeps,
          .inl ⟨rfl, .block sound (top ▸ .root)⟩⟩
      · have inside := (known.closed e mem).resolve_left more
        rv_run code' 162
        refine (ih _ (tall ▸ known.lower e mem inside) inside (by rv_fact) (by rv_fact)
          rfl).mono ?_
        rintro ⟨_, w, _⟩ ⟨rfl, same, ⟨rfl, good⟩ | ⟨rfl, z, inside, w8, path, off', bad, w25, step⟩⟩
        all_goals
          dsimp only at same ⊢
          replace same : Keeps calm w _ := same
        · exact ⟨rfl, (by rv_keeps : Keeps calm w u), .inl ⟨rfl, .block sound good⟩⟩
        · refine ⟨rfl, (by rv_keeps : Keeps calm w u), .inr ⟨rfl, z, inside, w8, .step
            ⟨mem, fun same => bad (same ▸ clean), off, clean⟩ path, off', bad, w25, .inr ?_⟩⟩
          rcases step with ⟨w12, w24, rfl⟩ | step
          · exact ⟨w12, w24⟩
          · exact step
    · refine .done ⟨rfl, by dsimp only; rv_keeps, .inr ⟨rfl, e, mem, v8, .here, off, failed,
        failed, .inl ⟨?_, ?_, rfl⟩⟩⟩
      all_goals
        dsimp only
        rv_fact

end BtcLean.Impl.ISA.RV64.Chain
