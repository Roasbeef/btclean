import BtcLean.Impl.ISA.RV64.Chain.MostWork.WalkDown
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode

/-!
  # The walk from a candidate down to the active chain in Core on x86-64

  Checked claims:
  * `leads_walkDown`: the walk ends at the active chain if the node can follow the candidate.
    Otherwise it ends at the first failed entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BlockTree ChainPlace ChainView KnownBlocks OnPath PathDown
  SelectionAt Sound Usable)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat}
  {K : ChainPlace} {V : ChainView} {e z fs : Word} {m : Memory} {r u : Nat → Word} {g : Flags}

/-- A number is small in its form with 64 bits. -/
private theorem small_word {i b : Nat} (small : i < b) (fits : b < 2 ^ 64) :
    BitVec.ofNat 64 i < BitVec.ofNat 64 b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The signed form of a small number with 32 bits is the number. -/
private theorem narrow {i : Nat} (small : i < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
  have low : BitVec.ofNat 64 i < 2147483648#64 := small_word small (by decide)
  generalize BitVec.ofNat 64 i = w at *
  bv_decide

/-- The number of entries in an array of pointers. -/
private theorem array_size {a : Word} {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * n) - a) 3) =
      BitVec.setWidth 32 (BitVec.ofNat 64 n) := by
  have low : BitVec.ofNat 64 n < 2147483648#64 := small_word small (by decide)
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

/-- A number with 32 bits. -/
private theorem narrow_nat {i : Nat} (low : i < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toNat = i := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A small number is not negative. -/
private theorem narrow_int {i : Nat} (small : i < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toInt = i := by
  have value := narrow_nat (i := i) (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

/-- A number with 32 bits is small if its signed form is not negative. -/
private theorem narrow_up {i : Nat} (low : i < 2 ^ 32)
    (up : 0 ≤ (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toInt) : i < 2 ^ 31 := by
  have value := narrow_nat low
  rw [BitVec.toInt_eq_toNat_cond, value] at up
  split at up <;> omega

/-- The registers that the test does not change. -/
local notation "still" => [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The end of the test. The program goes on at +576 if the entry is in the active chain. -/
private def Tested (K : ChainPlace) (V : ChainView) (e : Word) (u : Nat → Word) (m : Memory)
    (fs : Word) (s : State) : Prop :=
  s.mem = m ∧ s.fsBase = fs ∧ Keeps still s.regs u ∧ Forward s.regs ∧
    (s.pc = coreAMD64FindMostWorkBase + 576#64 ∧ K.tree.Joined V.active e ∨
      s.pc = coreAMD64FindMostWorkBase + 155#64 ∧ ¬K.tree.Joined V.active e)

set_option maxRecDepth 65536 in
/-- The test whether the entry `e` in RBX is in the active chain. -/
private theorem leads_joined (code : ChainCode p m) (known : KnownBlocks K.tree K.known)
    (here : SelectionAt (user p) H S K V m) (mem : e ∈ K.known) (u3 : u 3 = e)
    (u14 : u 14 = K.state) (df : Forward u) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 195#64, u, g, m, fs⟩ (Tested K V e u m fs) := by
  have code' := code.chain .findMostWork
  have entry := here.entries e mem
  have ⟨_, _, prev, height, txs, status, _⟩ := entry
  have shown : Shown (reads p) 8 (e, 152) := entry.shown
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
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
  have apart (v : Nat → Word) (g : Flags) (kept : Keeps still v u) (df : Forward v)
      (off : ¬K.tree.Joined V.active e) :
      Leads p lib ⟨coreAMD64FindMostWorkBase + 155#64, v, g, m, fs⟩ (Tested K V e u m fs) :=
    .done ⟨rfl, rfl, kept, df, .inr ⟨rfl, off⟩⟩
  x_run code' 112 202
  refine leads_branch (fun up => ?_) fun down => ?_
  · have small := narrow_up low up
    x_run code' 144
    rw [array_size short, narrow_int small, narrow_int short]
    refine leads_branch (fun behind => ?_) fun before => ?_
    · have off := place (by omega)
      x_run code' 155 209
      refine leads_branch (fun none => ?_) fun _ =>
        apart _ _ (by x_keeps) (by x_fact) off
      have zero := counted.resolve_left (not_not_intro none)
      rw [tall] at zero
      x_run code' 155 209
      rw [zero, ite_eq_left (by decide)]
      exact apart _ _ (by x_keeps) (by x_fact) off
    · have lt : i < V.active.length := by omega
      have item := here.items i _ (List.getElem?_eq_getElem lt)
      have cell : Shown (reads p) 8 (V.array + BitVec.ofNat 64 (8 * i), 8) :=
        ⟨by
          have := here.array.aligned
          dsimp only at this ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega, here.array.read.field (8 * i) 8 (by omega)⟩
      rw [show BitVec.ofNat 64 (8 * i) =
          BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) <<< 3 by
        rw [BitVec.ofNat_mul, narrow small]
        generalize BitVec.ofNat 64 i = w
        bv_decide] at item cell
      x_run code' 144 576
      have held : V.active[(K.tree.height e).toNat]? = some V.active[i] := by
        rw [tall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getElem?_eq_getElem lt]
      refine leads_branch (fun same => ?_) fun other => ?_
      · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact,
          .inl ⟨rfl, held.trans (congrArg some same)⟩⟩
      · have off : ¬K.tree.Joined V.active e := fun joined =>
          other (Option.some.inj (joined.symm.trans held)).symm
        x_run code' 155 209
        refine leads_branch (fun none => ?_) fun _ =>
          apart _ _ (by x_keeps) (by x_fact) off
        have zero := counted.resolve_left (not_not_intro none)
        rw [tall] at zero
        x_run code' 155 209
        rw [zero, ite_eq_left (by decide)]
        exact apart _ _ (by x_keeps) (by x_fact) off
  · have tall' : BitVec.ofNat 64 i ≠ 0#64 := by
      rintro zero
      rw [zero] at down
      exact down (by decide)
    rw [tall] at counted
    have real := counted.resolve_right tall'
    x_run code' 155 209
    rw [ite_eq_right real]
    have large : ¬i < 2 ^ 31 := fun small => down (by
      rw [narrow_int small]
      omega)
    exact apart _ _ (by x_keeps) (by x_fact) (place (by omega))

/-- The flags in the status. -/
private theorem flags_low {x : Word} :
    (BitVec.setWidth 8 x &&& 8#8 = 0#8 ↔ x &&& 8#64 = 0#64) ∧
      (BitVec.setWidth 32 x &&& 96#32 = 0#32 ↔ x &&& 96#64 = 0#64) := by
  constructor <;> constructor <;> intro h <;> bv_decide

/-- The registers that the walk does not change. -/
local notation "calm" => [4, 12, 14, 15]

/-- The end of the walk: the node can follow the entry `e`, or RBX is the first failed entry. RSI
tells whether the walk has moved. RBP is the entry after the last step. -/
def WalkEnd (K : ChainPlace) (V : ChainView) (e : Word) (u : Nat → Word) (m : Memory) (fs : Word)
    (s : State) : Prop :=
  s.mem = m ∧ s.fsBase = fs ∧ Keeps calm s.regs u ∧ Forward s.regs ∧
    (s.pc = coreAMD64FindMostWorkBase + 576#64 ∧ Usable K.tree V.active V.status e ∨
      s.pc = coreAMD64FindMostWorkBase + 240#64 ∧ ∃ z ∈ K.known, s.regs 3 = z ∧
        PathDown K.tree (OnPath K V z) z e ∧ ¬K.tree.Joined V.active z ∧
          V.status z &&& 96#64 ≠ 0#64 ∧ (s.regs 13).setWidth 32 ≠ 0#32 ∧
            (s.regs 6 = u 6 ∧ s.regs 5 = u 5 ∧ z = e ∨ s.regs 6 = 1#64 ∧ s.regs 5 = z))

set_option maxRecDepth 65536 in
/-- The walk starts at the entry in RBX. -/
theorem leads_walkDown (code : ChainCode p m) (known : KnownBlocks K.tree K.known)
    (here : SelectionAt (user p) H S K V m) (stored : ∀ e ∈ K.known, V.status e &&& 8#64 ≠ 0#64)
    (mem : e ∈ K.known) (u3 : u 3 = e) (u14 : u 14 = K.state) (df : Forward u) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 195#64, u, g, m, fs⟩ (WalkEnd K V e u m fs) := by
  induction tall : (K.tree.height e).toNat using Nat.strong_induction_on generalizing e u g with
  | _ n ih =>
    have code' := code.chain .findMostWork
    have entry := here.entries e mem
    have ⟨_, _, prev, _, _, status, _⟩ := entry
    have shown : Shown (reads p) 8 (e, 152) := entry.shown
    refine (leads_joined code known here mem u3 u14 df).bind ?_
    rintro ⟨_, v, _, _, _⟩ ⟨rfl, rfl, kept, df, ⟨rfl, on⟩ | ⟨rfl, off⟩⟩
    · exact .done ⟨rfl, rfl, by dsimp only at kept ⊢; x_keeps, df, .inl ⟨rfl, .joined on⟩⟩
    dsimp only at kept here df ⊢
    replace kept : Keeps still v u := kept
    have v3 : v 3 = e := by x_fact
    have data := stored e mem
    x_run code' 174 240
    rw [status, ite_eq_right fun none => data (flags_low.1.mp none)]
    x_run code' 174 240
    refine leads_branch (fun clean => ?_) fun failed => ?_
    · replace clean := flags_low.2.mp clean
      x_run code' 192 576
      rw [prev]
      have sound : Sound V.status e := ⟨clean, data⟩
      refine leads_branch (fun top => ?_) fun more => ?_
      · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact,
          .inl ⟨rfl, .block sound (top ▸ .root)⟩⟩
      · have inside := (known.closed e mem).resolve_left more
        x_run code' 195
        refine (ih _ (tall ▸ known.lower e mem inside) inside (by x_fact) (by x_fact) (by x_fact)
          rfl).mono ?_
        rintro ⟨_, w, _, _, _⟩ ⟨rfl, rfl, same, df,
          ⟨rfl, good⟩ | ⟨rfl, z, inside, w3, path, off', bad, w13, step⟩⟩
        all_goals
          dsimp only at same df ⊢
          replace same : Keeps calm w _ := same
        · exact ⟨rfl, rfl, (by x_keeps : Keeps calm w u), df, .inl ⟨rfl, .block sound good⟩⟩
        · refine ⟨rfl, rfl, (by x_keeps : Keeps calm w u), df, .inr ⟨rfl, z, inside, w3, .step
            ⟨mem, fun same => bad (same ▸ clean), off, clean⟩ path, off', bad, w13, .inr ?_⟩⟩
          rcases step with ⟨w6, w5, rfl⟩ | step
          · exact ⟨w6, w5⟩
          · exact step
    · refine .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact, .inr ⟨rfl, e, mem, by x_fact,
        .here, off, fun none => failed (flags_low.2.mpr none), ?_, .inl ⟨?_, ?_, rfl⟩⟩⟩
      · dsimp only
        simp only [↓readPut]
        rwa [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      all_goals
        dsimp only
        x_fact

end BtcLean.Impl.ISA.X86.Chain
