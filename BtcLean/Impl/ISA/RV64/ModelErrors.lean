import BtcLean.Impl.ISA.RV64.EngineParseInvalid
import BtcLean.Impl.ISA.RV64.ModelRuntime

/-!
  # The errors of NewEngine in the example on RV64

  Checked claims:
  * The runtime of the example joins the four texts of an error, and it copies the value of
    each error to a new place.
  * These answers change no byte outside two areas behind the two stacks.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (copyError destination copyRead)
open BtcLean.Impl.ISA.RV64.Runtime (ret)
open BtcLean.Impl.ISA.Spend.Malformed (target)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Storage Keeps ConcatInput MadeString Boxed ErrorValueAt
  messageSize stringBytes)

/-- The bytes outside the two areas for errors. -/
def calm (x : Word) : Prop :=
  x.toNat < 0x4050000 ∨ x.toNat = 0x405ffff ∨ 0x4070000 ≤ x.toNat

variable {s start : State} {m : Memory} {sp ptr len src g x : Word}
  {parts : List (Word × Word)} {protect : Word → Prop}

/-- The two places for the value of an error. -/
private theorem shelf_place (sp text : Word) :
    (shelf sp text).toNat = 0x4050000 ∨ (shelf sp text).toNat = 0x4060000 := by
  unfold shelf target destination
  split
  · split
    · exact .inr (by decide)
    · exact .inl (by decide)
  split
  · exact .inl (by decide)
  · exact .inr (by decide)

/-- The place is free, aligned and outside the frame of the caller. -/
private theorem shelf_room (sp text : Word) :
    Storage calm permissions.readable (shelf sp text) 24 ∧ (shelf sp text).toNat % 8 = 0 ∧
      DisjointRead sp 296 (shelf sp text) 24 := by
  have place := shelf_place sp text
  refine ⟨⟨fun zero => ?_, readable_from (by omega) (by omega), interval (by omega)
    fun x lo hi mine => ?_⟩, by omega, fun j lt => ?_⟩
  · rw [zero] at place
    exact absurd place (by decide)
  · unfold calm at mine
    omega
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have small := sp.isLt
  by_cases far : sp.toNat + 296 ≤ 0x4050000 ∨ 0x4070000 ≤ sp.toNat
  · omega
  have dest : (shelf sp text).toNat = if 0x4050018 ≤ sp.toNat then 0x4050000 else 0x4060000 := by
    unfold shelf destination
    rw [ite_eq_right far]
    by_cases high : 0x4050018 ≤ sp.toNat
    · rw [ite_eq_left (.inr high), ite_eq_left high]
      decide
    · rw [ite_eq_right (by omega), ite_eq_right high]
      decide
  rw [dest]
  split <;> omega

/-- A copy to such a place changes no other byte. -/
private theorem copied (room : Storage calm permissions.readable ptr 24) :
    Keeps calm m (copyError m src ptr) := by
  intro x mine
  refine ite_eq_right fun hit => ?_
  have outside := room.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside mine

private theorem box_reply (pc : s.pc = btcdRV64ConvTBase) :
    respond s = some (ret s (shelf (s.regs 2) (readLE s.mem (s.regs 11 + 8) 8)) 0 0
      (copyError s.mem (s.regs 11) (shelf (s.regs 2) (readLE s.mem (s.regs 11 + 8) 8)))) := by
  refine respond_of ?_ fun x mine =>
    copied (shelf_room _ _).1 x (.inl (mine.1.trans (by decide)))
  unfold answer
  dsimp only
  rw [pc, ite_eq_right (by decide), ite_eq_left rfl]

/-- The text of an error goes to the first area. -/
private theorem text_kept (few : messageSize (Next.strings s.regs) ≤ 0xffff) :
    Storage calm permissions.readable (EngineWitness.window 5)
        (messageSize (Next.strings s.regs)) ∧
      Keeps calm s.mem
        (VerifyMessage.write s.mem (EngineWitness.window 5) (Next.strings s.regs)) := by
  have first : (EngineWitness.window 5).toNat = 0x4050000 := by decide
  have room : Storage calm permissions.readable (EngineWitness.window 5)
      (messageSize (Next.strings s.regs)) := by
    refine ⟨by decide, readable_from (by omega) (by omega), interval (by omega)
      fun x lo hi mine => ?_⟩
    unfold calm at mine
    omega
  refine ⟨room, fun x mine => dite_eq_right fun hit => ?_⟩
  have outside := room.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside mine

private theorem text_reply (pc : s.pc = btcdRV64ConcatString4Base)
    (few : messageSize (Next.strings s.regs) ≤ 0xffff) :
    respond s = some (ret s (EngineWitness.window 5) (word (messageSize (Next.strings s.regs))) 0
      (VerifyMessage.write s.mem (EngineWitness.window 5) (Next.strings s.regs))) := by
  refine respond_of ?_ fun x mine => (text_kept few).2 x (.inl (mine.1.trans (by decide)))
  unfold answer
  dsimp only
  rw [pc, ite_eq_left rfl]

/-- The runtime copies the value of each error. The caller may rely on all bytes outside the
two areas. -/
theorem box_runtime (keep : ∀ x, protect x → calm x) :
    NewEngine.Runtime permissions respond protect start := by
  intro s _ pc _ _ _
  obtain ⟨room, lined, apart⟩ := shelf_room (s.regs 2) (readLE s.mem (s.regs 11 + 8) 8)
  exact ⟨_, box_reply pc, ⟨rfl, rfl, rfl, fun x mine => copied room x (keep x mine)⟩,
    ⟨room.1, room.2.1, room.2.2.mono fun x no mine => no (keep x mine)⟩, lined, apart,
    fun off fits => copyRead _ _ _ off 8 fits⟩

/-- A text in free memory lies in one of the two areas. The value goes to the other one. -/
private theorem target_apart (storage : Storage calm permissions.readable ptr len.toNat)
    (far : sp.toNat + 296 ≤ 0x4050000 ∨ 0x4070000 ≤ sp.toNat) :
    DisjointRead (shelf sp ptr) 24 ptr len.toNat := by
  obtain ⟨-, -, fits, free⟩ := storage
  have dest : (shelf sp ptr).toNat = if ptr.toNat < 0x4060000 then 0x4060000 else 0x4050000 := by
    unfold shelf target
    rw [ite_eq_left far]
    split <;> decide
  intro j lt
  have at_ : (ptr + BitVec.ofNat 64 j).toNat = ptr.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have here : ¬calm (ptr + BitVec.ofNat 64 j) := free j lt
  unfold calm at here
  rw [at_] at here
  rw [BitVec.toNat_sub, at_, dest]
  split
  · rename_i low
    have : ptr.toNat + j < 0x405ffff := by
      by_contra high
      have : ¬calm (ptr + BitVec.ofNat 64 (0x405ffff - ptr.toNat)) := free _ (by omega)
      unfold calm at this
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    omega
  · omega

/-- The runtime makes the text and the value of an error of the tokenizer. -/
theorem error_runtime (far : sp.toNat + 296 ≤ 0x4050000 ∨ 0x4070000 ≤ sp.toNat) :
    Next.ErrorRuntime respond calm permissions.readable start sp g := by
  intro s _ stack _ why
  constructor
  · intro pc _ _ _ input
    have size := input.2.2
    have width : (word (messageSize (Next.strings s.regs))).toNat =
        messageSize (Next.strings s.regs) := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨room, keep⟩ := text_kept (s := s) (by omega)
    exact ⟨_, text_reply pc (by omega), ⟨rfl, rfl, rfl, keep⟩,
      VerifyMessage.made (len := word _) (by rwa [width]) width⟩
  intro pc _ _ _ _ _ ptr len storage value
  refine ⟨_, box_reply pc, ?_⟩
  rw [value.2.1]
  obtain ⟨room, lined, -⟩ := shelf_room (s.regs 2) ptr
  have apart := target_apart (sp := s.regs 2) storage (by rwa [stack])
  refine ⟨⟨rfl, rfl, rfl, copied room⟩, room, lined, apart, ?_, ?_⟩
  · have first := copyRead s.mem (s.regs 11) (shelf (s.regs 2) ptr) 0 8 (by decide)
    rw [add_zero, add_zero] at first
    exact ⟨first.trans value.1, (copyRead _ _ _ 8 8 (by decide)).trans value.2.1,
      (copyRead _ _ _ 16 8 (by decide)).trans value.2.2⟩
  refine List.ext_getElem (by simp only [stringBytes, List.length_ofFn]) fun i one two => ?_
  simp only [stringBytes, List.length_ofFn] at two
  simp only [stringBytes, List.getElem_ofFn]
  exact ite_eq_right (Nat.not_lt.mpr (apart i two))

end BtcLean.Impl.ISA.RV64.Model
