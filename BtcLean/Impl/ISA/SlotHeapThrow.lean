import BtcLean.Impl.ISA.HeapGrantChanges
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.SlotHeapReplies
import BtcLean.Impl.ISA.ThrownFlight
import BtcLean.Impl.ISA.X86.ErrorText
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # Exceptions with the slot allocator

  To show that the contract of the exception runtime can be met, one needs a
  result for each of its calls. These results depend on the allocator only,
  so they are the same for both instruction sets.

  Checked claims:
  * `SlotHeap.unique`: a block has one size.
  * `SlotHeap.describes`: the constructor of an exception can get a block for
    the text and connect it with the object.
  * `SlotHeap.releases_both`: both blocks of an exception can be released.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (ErrorText StackReads.four)

/-- Records of the exception runtime that admit every state. -/
def Flight.free {ok : Word → Prop} (H : Heap ok) : Flight H :=
  ⟨fun _ _ => True, fun _ => True, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace SlotHeap

variable {ok : Word → Prop} {arena : Word} {blank m : Memory} {rs : List (Word × Nat)}
  {w : Nat} {own : ∀ i < 2 ^ w, ok (arena + word i)} {obj rep b : Word} {k n n' : Nat}

/-- A block has one size. -/
theorem unique (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (one : (slotHeap ok blank arena own).block m b n)
    (two : (slotHeap ok blank arena own).block m b n') : n = n' := by
  obtain ⟨i, lt, eq, -, size⟩ := one
  obtain ⟨j, lt', eq', -, size'⟩ := two
  obtain rfl := slot_inj fit lt lt' (eq.symm.trans eq')
  exact size.symm.trans size'

/-- The memory in which the object `obj` has the text block `rep`. -/
private def linked (m : Memory) (obj rep : Word) (n : Nat) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 m (obj + 8#64) (rep + 24#64)) (rep + 8#64) (word n))
    (rep + 16#64) 0

private def linkSlots (obj rep : Word) : List (Word × Nat) :=
  [(obj + 8#64, 8), (rep + 8#64, 8), (rep + 16#64, 4)]

private theorem linked_changes : Changes (linkSlots obj rep) m (linked m obj rep n) :=
  ((storeLE_changes.mono (by simp [linkSlots])).trans
    (storeLE_changes.mono (by simp [linkSlots]))).trans (storeLE_changes.mono (by simp [linkSlots]))

private theorem linked_text {H : Heap ok} (live : H.block (linked m obj rep n) rep (n + 25))
    (apart : Apart (rep, n + 25) (obj + 8#64, 8)) : ErrorText H (linked m obj rep n) obj rep n := by
  have part8 : Part (rep + 8#64, 8) (rep, n + 25) := Part.at_ (s := (rep, n + 25)) 8#64 8 (by
    change 8 + 8 ≤ n + 25; omega)
  have part16 : Part (rep + 16#64, 4) (rep, n + 25) := Part.at_ (s := (rep, n + 25)) 16#64 4 (by
    change 16 + 4 ≤ n + 25; omega)
  have fields : Apart (rep + 16#64, 4) (rep + 8#64, 8) := by
    have := Apart.behind (a := rep + 8#64) (n := 4) (k := 8) 8#64 (by decide) (by decide)
    rwa [BitVec.add_assoc] at this
  refine ⟨live, ?_, ?_, ?_⟩
  · refine (storeLE_changes.read (Clear.single (apart.mono part16).reads)).trans ?_
    refine (storeLE_changes.read (Clear.single (apart.mono part8).reads)).trans ?_
    exact Scan.read_eight ..
  · refine (storeLE_changes.read (Clear.single fields.reads)).trans ?_
    exact Scan.read_eight ..
  · rw [linked, StackReads.four]
    decide

/-- The constructor can get a block for the text and connect it with the
object. Every byte that changes satisfies `ok` or lies in the object. -/
theorem describes (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) (small : n ≤ 1024)
    (mine : (slotHeap ok blank arena own).Owned m obj 16)
    (room : (slotHeap ok blank arena own).room m (k + 1)) :
    ∃ heap rep, (slotHeap ok blank arena own).Grant ((obj, 16) :: rs) m heap (n + 25) rep ∧
      ErrorText (slotHeap ok blank arena own) heap obj rep n ∧
      ∀ x, ¬ok x → 16 ≤ (x - obj).toNat → heap x = m x := by
  obtain ⟨mid, rep, grant, still⟩ := grants (n := n + 25) (rs := (obj, 16) :: rs) even low fit
    (by omega) (by unfold largeLimit; omega) (units_one (n := n + 25) (by omega) ▸ room)
  have apart : Apart (rep, n + 25) (obj + 8#64, 8) :=
    Apart.of_reads (r := (obj + 8#64, 8)) (grant.apart (mine.field 8 8 (by decide)))
  have live := grant.owned
  have mine' : (slotHeap ok blank arena own).Owned mid obj 16 :=
    fun i lt => grant.taken _ (mine i lt)
  have filled := grant.changes (linked_changes (obj := obj) (n := n)) (by
    simp only [linkSlots, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨mine'.field 8 8 (by decide), live.field 8 8 (by omega), live.field 16 4 (by omega)⟩)
    (by
      simp only [linkSlots, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          Part.at_ (s := (obj, 16)) 8#64 8 (by change 8 + 8 ≤ 16; decide)⟩,
        ⟨_, List.mem_cons_self, Part.at_ (s := (rep, n + 25)) 8#64 8 (by
          change 8 + 8 ≤ n + 25; omega)⟩,
        ⟨_, List.mem_cons_self, Part.at_ (s := (rep, n + 25)) 16#64 4 (by
          change 16 + 4 ≤ n + 25; omega)⟩⟩)
  refine ⟨_, rep, filled, linked_text filled.live apart, fun x no far =>
    (linked_changes x (outside_iff.mpr ?_)).trans (still x no)⟩
  have free {o : Word} {j : Nat} (hit : (x - (rep + o)).toNat < j) (fit : o.toNat + j ≤ n + 25) :
      False := by
    have inside : (x - rep).toNat < n + 25 := by
      have := Part.at_ (s := (rep, n + 25)) o j fit x hit
      exact this
    have := (slotHeap ok blank arena own).usable _ _ (grant.fresh _ inside)
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at this
    exact no this
  simp only [linkSlots, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨fun hit => ?_, fun hit => free hit (by change 8 + 8 ≤ _; omega),
    fun hit => free hit (by change 16 + 4 ≤ _; omega)⟩
  have inside : (x - obj).toNat < 16 := Part.at_ (s := (obj, 16)) 8#64 8 (by
    change 8 + 8 ≤ 16; decide) x hit
  omega

/-- The block of the text and the block of the object can be released. Every
byte that changes satisfies `ok`. -/
theorem releases_both (text : (slotHeap ok blank arena own).block m rep n)
    (object : (slotHeap ok blank arena own).block m obj n') (other : obj ≠ rep) :
    ∃ heap mid, (slotHeap ok blank arena own).Release rs m mid rep n ∧
      (slotHeap ok blank arena own).Release rs mid heap obj n' ∧ ∀ x, ¬ok x → heap x = m x := by
  obtain ⟨mid, one, still⟩ := releases (rs := rs) text
  obtain ⟨heap, two, fixed⟩ := releases (rs := rs) (one.blocks _ _ object other)
  exact ⟨heap, mid, one, two, fun x no => (fixed x no).trans (still x no)⟩

end SlotHeap

end BtcLean.Impl.ISA
