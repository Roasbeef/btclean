import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.NodeMade
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Site
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The new node of the header table in Core on x86-64

  Checked claims:
  * `index_node`: the function makes a node with the block hash and an index entry with
    the fields of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  leads_pause leads_new handed_back Handed Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word} {x : BlockHeader}
  {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}

/-- A copy with eight more bytes. -/
private theorem copy_eight {a b : Word} {n : Nat} (copy : Copy m heap a b n)
    (same : readLE heap (a + BitVec.ofNat 64 n) 8 = readLE m (b + BitVec.ofNat 64 n) 8) :
    Copy m heap a b (n + 8) := fun i lt => by
  by_cases less : i < n
  · exact copy i less
  · have one := readLE_byte heap (a + BitVec.ofNat 64 n) (w := 8) (i := i - n) (by decide)
      (by omega)
    have two := readLE_byte m (b + BitVec.ofNat 64 n) (w := 8) (i := i - n) (by decide) (by omega)
    rw [same, two, Tokenizer.word, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (Nat.not_lt.mp less)] at one
    exact one.symm

/-- A field that was stored with four bytes. -/
local macro "stored" : tactic => `(tactic|
  (x_fact <;> first | rfl | simp only [BitVec.ushiftRight_zero, clip_four, narrow_wide]))

set_option maxRecDepth 65536 in
/-- The function makes the node. The registers then hold the arguments of the insertion. -/
theorem index_node (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (frame : IndexFrame p fs r m heap) (same : Frozen (user p) m heap)
    (changes : Changes [(r 4 - 4568#64, 4568)] m heap) (regs : IndexRegs M r u) (u5 : u 5 = r 6)
    (index : readLE heap (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash))
    (u13 : u 13 = hashCode x.hash) (hash : Spells (r 4 - 264#64) x.hash.bytes heap) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 176#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 369#64) fs fun v out =>
        ∃ z, NodeMade p H fs z x r m out ∧ IndexRegs M r v ∧ v 5 = r 6 ∧ v 7 = M + 480#64 ∧
          v 6 = BitVec.ofNat 64 (bucketOf n x.hash) ∧ v 2 = hashCode x.hash ∧ v 1 = z ∧
          v 8 = 1#64) := by
  obtain ⟨host, _, _, _, _, _, _, cover, _, _, stack, top, stackTaken, _, _, _, _, _, _, _, _, _,
    gap, head, _, _, _, _, _, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u4, u12, u14, u15, df⟩ := regs
  have code' := frame.code .addToBlockIndex
  have head := head.frozen same
  have low : Part (r 4 - 4568#64, 4568) (r 4 - 4568#64, 4576) := .head (by decide)
  have step : Since H [] _ 0 m heap := .changes changes (by simpa using used_part stackTaken low)
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 304#64, 8)] heap mid ∧
    readLE mid (r 4 - 304#64) 8 = 2192474#64 ∧ HeaderAt (user p) (r 6) x mid ∧
    Frozen (user p) m mid) ⟨by region, by x_fact, head, same⟩ ?_
  clear same head code'
  rintro mid ⟨stores, ret, head, same⟩
  have same1 : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores (by simpa using by region)
  have hash := spells_across hash stores x.hash.length_val (clear_cons (by region) clear_nil)
  have index : readLE mid (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash) := by x_fact
  have frame := frame.copied host same1 (changes_copy stores (by simpa using by region))
  have all := changes.trans (changes_parts stores (by simpa using by region))
  have step : Since H [] _ 0 m mid := .changes all (by simpa using used_part stackTaken low)
  x_heap (leads_new (n := 200) cover.heaps (room := by
    rw [units_one (by decide)]
    obtain ⟨k, room⟩ := room
    exact step.left ⟨k + units (8 * (4 * ks.length + 32)) + 1, by
      rwa [Nat.zero_add, Nat.add_assoc]⟩)) with q out same2 kept1 grant
  obtain ⟨z, q0⟩ : ∃ z, q 0 = z := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (z, 200) := granted_own (p := user p) grant
  have taken := step.owned stackTaken
  have stackGap : Apart (r 4 - 4568#64, 4576) (z, 200) :=
    ((unused_grant grant).apart taken).symm
  have made : Since H [] [(r 4 - 4568#64, 4568)] 1 m out := (step.trans (.grant grant) (by simp)
    fun q mem => .inl ⟨_, .head _, by
      rw [List.mem_singleton.mp mem]
      region⟩).less (by rw [units_one (by decide)])
  have fresh : Unused H m (z, 200) := (unused_grant grant).since step
  have still (a : Word) (k : Nat) (part : Part (a, k) (r 4 - 296#64, 304)) :
      Copy mid out a a k :=
    keeps_copy grant.keeps (used_part taken (part.trans (by region)))
      (by simpa using Apart.mono_right (by region) part)
  have frame := frame.copied host same2 (still _ _ (by region))
  have index : readLE out (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash) := by
    have := still (r 4 - 288#64) 8 (by region)
    x_fact
  have hash : Spells (r 4 - 264#64) x.hash.bytes out := fun i lt =>
    (still (r 4 - 264#64) 32 (by region) i (lt_of_lt_of_eq lt x.hash.length_val)).trans (hash i lt)
  have code' := frame.code .addToBlockIndex
  have ⟨object, version, _, root, time, bits, nonce⟩ := head
  have ⟨shown, fixed⟩ := object.user
  x_run code' 369
  refine leads_pause (known := fun fin => Changes [(z, 200)] out fin ∧
    Copy out fin (z + 8#64) (r 4 - 264#64) 32 ∧ Copy out fin (z + 136#64) (r 6 + 36#64) 44 ∧
    readLE fin (z + 132#64) 4 = readLE out (r 6) 4 ∧ readLE fin (z + 112#64) 4 = 0#64 ∧
    readLE fin (z + 120#64) 8 = 0#64 ∧ readLE fin (z + 48#64) 8 = 0#64 ∧
    readLE fin (z + 56#64) 8 = 0#64 ∧ readLE fin (z + 64#64) 4 = 0#64 ∧
    readLE fin (z + 128#64) 4 = 0#64 ∧ Frozen (user p) m fin)
    ⟨by region, ?_, ?_, by stored, by stored, by x_fact, by x_fact, by x_fact, by stored,
      by stored, same⟩ ?_
  · exact copy_eight (n := 24) (copy_eight (n := 16) (copy_eight (n := 8) (copy_eight (n := 0)
      copy_zero (by x_fact)) (by x_fact)) (by x_fact)) (by x_fact)
  · exact copy_four (n := 40) (copy_eight (n := 32) (copy_eight (n := 24) (copy_eight (n := 16)
      (copy_eight (n := 8) (copy_eight (n := 0) copy_zero (by x_fact)) (by x_fact)) (by x_fact))
        (by x_fact)) (by x_fact)) (by stored)
  clear same code'
  rintro fin ⟨stores2, text, copied, first, count, total, previous, skip, height, status, same⟩
  have here : Part (z, 200) (z, 200) := .refl
  have mine : H.Owned out z 200 := H.inside out z 200 grant.live
  have last : Since H [] [(z, 200)] 0 out fin := .changes stores2 (by simpa using mine)
  have same3 : Frozen (user p) out fin :=
    changes_frozen (p := user p) stores2 (by simpa using own.write)
  have fields : EntryFields z x fin := by
    refine ⟨count, total, first.trans version, fun i lt => ?_, ?_, ?_, ?_⟩
    · exact (copied i (lt_of_lt_of_le lt (by rw [Hash256.bytes, Hash256.length_val]; decide))).trans
        (root i lt)
    · x_fact
    · x_fact
    · x_fact
  have frame := frame.copied host same3 (changes_copy stores2 (by simpa using by region))
  refine .done ⟨rfl, rfl, z, ⟨frame, same, (made.trans last (by simp) fun q mem => .inr
    (List.mem_singleton.mp mem ▸ fresh)).less (by simp), own, last.blocks _ _ (by decide)
      grant.nonzero grant.live (by simp), fresh, fun i lt => ?_, fields, previous, skip, height,
      status⟩, ?_⟩
  · exact (text i (lt_of_lt_of_eq lt x.hash.length_val)).trans (hash i lt)
  · refine ⟨by constructor <;> x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
