import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Sealed

/-!
  # A new node in the header table on RV64

  Checked claims:
  * `TableAt.linkOwned`: the insertion only changes memory in use.
  * `TableAt.added`: the table with the links of the new node and the new number
    of nodes is a table again. From then on the program does not write the
    block hash and the hash code of the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The block hash and the hash code of the node at `x`. -/
def nodeSeal (x : Word) : List (Word × Nat) := [(x + 8#64, 32), (x + 192#64, 8)]

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h b x : Word} {n : Nat}
  {ks ks' : List Word} {name : Word → Hash256} {m heap : Memory} {S : List (Word × Nat)}

/-- A node survives if other bytes are sealed. -/
theorem NodeAt.sealed {k : Hash256} (node : NodeAt p x k m) (gap : ∀ s ∈ S, Apart s (x, 8)) :
    NodeAt (p.sealed S) x k m :=
  { node with
    next := node.next.sealed gap
    given := node.given.sealed
    tail := node.tail.sealed }

/-- What the insertion may change. -/
abbrev linkRanges (h b : Word) (n : Nat) (ks : List Word) (x : Word) : List (Word × Nat) :=
  (h + 16#64, 16) :: (b, 8 * n) :: (x, 8) :: ks.map fun y => (y, 8)

/-- These ranges are in use. -/
theorem TableAt.linkOwned (table : TableAt p H h b n ks name m) (live : H.block m x 200) :
    ∀ q ∈ linkRanges h b n ks x, H.Owned m q.1 q.2 := by
  intro q mem
  simp only [linkRanges, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
  · exact used_part table.taken (show Part (h + 16#64, 16) (h, 56) by region)
  · exact table.used (b, 8 * n) (by simp [tableParts])
  · exact used_part (H.inside _ _ _ live) (show Part (x, 8) (x, 200) by region)
  · exact used_part (table.live y mem) (show Part (y, 8) (y, 200) by region)

/-- The table with the new node. -/
theorem TableAt.added (table : TableAt p H h b n ks name m)
    (changes : Changes (linkRanges h b n ks x) m heap)
    (row : RowAt heap b (h + 16#64) n (fun x => bucketOf n (name x)) ks')
    (perm : ks'.Perm (x :: ks))
    (size : readLE heap (h + 24#64) 8 = BitVec.ofNat 64 (ks.length + 1))
    (small : ks.length + 1 < 2 ^ 22) (own : Owned p.readable p.writable 8 (x, 200))
    (live : H.block m x 200) (key : Spells (x + 8#64) (name x).bytes m)
    (code : readLE m (x + 192#64) 8 = hashCode (name x)) (fresh : name x ∉ ks.map name)
    (gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q)
    (inside : ∀ s ∈ S, Part s (x + 8#64, 192)) (covers : ∀ s ∈ nodeSeal x, s ∈ S) :
    TableAt (p.sealed S) H h b n ks' name heap := by
  have length : ks'.length = ks.length + 1 := by simpa using perm.length_eq
  have apart (s : Word × Nat) (mem : s ∈ S) (q : Word × Nat)
      (part : q ∈ (h, 56) :: tableParts h b n ks) : Apart s q :=
    ((gap q part).mono (show Part (x + 8#64, 192) (x, 200) by region)).mono (inside s mem)
  have nodeGap (y : Word) (mem : y ∈ ks) : Apart (h, 48) (y, 200) :=
    (List.pairwise_cons.mp table.apart).1 (y, 200) (by simp [mem])
  have arrayGap (y : Word) (mem : y ∈ ks) : Apart (b, 8 * n) (y, 200) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp table.apart).2).1 (y, 200) (by simp [mem])
  have object := table.object
  have write : ∀ q ∈ linkRanges h b n ks x, Span p.writable q.1 q.2 := by
    intro q mem
    simp only [linkRanges, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact (show Owned p.readable p.writable 8 (h + 16#64, 16) by region).write
    · exact table.array.write
    · exact (show Owned p.readable p.writable 8 (x, 8) by region).write
    · exact (table.nodes y mem).next.write
  have same : Frozen p m heap := changes_frozen changes write
  have pos := table.some
  obtain ⟨taken, block, _⟩ := Heap.same changes (table.linkOwned live)
  have still {a : Word} {k : Nat} (one : Apart (h + 16#64, 16) (a, k))
      (two : Apart (b, 8 * n) (a, k)) (three : Apart (x, 8) (a, k))
      (four : ∀ y ∈ ks, Apart (y, 8) (a, k)) : Copy m heap a a k := by
    refine changes_copy changes fun q mem => ?_
    simp only [linkRanges, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact one
    · exact two
    · exact three
    · exact four y mem
  have objectGap : Apart (x, 200) (h, 56) := gap _ (.head _)
  have mine : Apart (x, 200) (b, 8 * n) := gap _ (by simp [tableParts])
  have nodes (y : Word) (mem : y ∈ ks) : Apart (x, 200) (y, 200) :=
    gap _ (by simp [tableParts, mem])
  have firstGap : Apart (h, 48) (b, 8 * n) := (List.pairwise_cons.mp table.apart).1 _ (.head _)
  have head : Copy m heap h h 16 := still (by region) (firstGap.symm.mono_right (by region))
    ((objectGap.mono (by region)).mono_right (by region))
    fun y mem => ((nodeGap y mem).symm.mono (by region)).mono_right (by region)
  have factor : Copy m heap (h + 32#64) (h + 32#64) 4 :=
    still (by region) (firstGap.symm.mono_right (by region))
      ((objectGap.mono (by region)).mono_right (by region))
      fun y mem => ((nodeGap y mem).symm.mono (by region)).mono_right (by region)
  have start := table.start
  have count := table.count
  have load := table.factor
  have stay {a : Word} {k : Nat} (one : Part (a, k) (x + 8#64, 192)) : Copy m heap a a k := by
    have two : Part (a, k) (x, 200) := one.trans (by region)
    refine still ?_ (mine.symm.mono_right two)
      ((show Apart (x, 8) (x + 8#64, 192) by region).mono_right one)
      fun y mem => ((nodes y mem).symm.mono (by region)).mono_right two
    exact (objectGap.symm.mono (by region)).mono_right two
  have hash' : Copy m heap (x + 8#64) (x + 8#64) 32 := stay (by region)
  have tail' : Copy m heap (x + 192#64) (x + 192#64) 8 := stay (by region)
  have name (y : Word) (mem : y ∈ x :: ks) : NodeAt (p.sealed S) y (name y) heap := by
    rcases List.mem_cons.mp mem with rfl | mem
    · have hash : Given (p.sealed S) 8 (y + 8#64, 32) :=
        given_sealed (by region) (covers (y + 8#64, 32) (by simp [nodeSeal])) .refl
      have tail : Given (p.sealed S) 8 (y + 192#64, 8) :=
        given_sealed (by region) (covers (y + 192#64, 8) (by simp [nodeSeal])) .refl
      refine ⟨own.toShown, (show Owned p.readable p.writable 8 (y, 8) by region).sealed fun s mem =>
        Apart.mono (show Apart (y + 8#64, 192) (y, 8) by region) (inside s mem), hash, ?_, tail, ?_⟩
      · exact fun i lt => (hash' i ((name y).length_val ▸ lt)).trans (key i lt)
      · exact (read_copied tail').trans code
    · exact ((table.nodes y mem).frozen same).sealed fun s inS =>
        (apart s inS (y, 200) (by simp [tableParts, mem])).mono_right (by region)
  have into (y : Word) (mem : y ∈ ks') : y ∈ x :: ks := perm.mem_iff.mp mem
  exact
    { object := object.sealed fun s mem => apart s mem _ (.head _)
      taken := fun i lt => by
        rw [taken]
        exact table.taken i lt
      array := table.array.sealed fun s mem => apart s mem _ (by simp [tableParts])
      held := table.held.imp_right fun ⟨live, gap⟩ => ⟨block ▸ live, gap⟩
      start := by rw [← start]; rv_fact
      count := by rw [← count]; rv_fact
      some := pos
      dense := by
        have := table.dense
        omega
      size := length ▸ size
      small := length ▸ small
      factor := by rw [← load]; rv_fact
      row := row
      nodes := fun y mem => name y (into y mem)
      live := fun y mem => by
        rcases List.mem_cons.mp (into y mem) with rfl | mem
        · exact fun i lt => taken ▸ H.inside _ _ _ live i lt
        · exact fun i lt => taken ▸ table.live y mem i lt
      apart := by
        have all : (tableParts h b n (x :: ks)).Pairwise Apart := by
          have old := table.apart
          simp only [tableParts, List.pairwise_cons, List.map_cons, List.mem_cons] at old ⊢
          refine ⟨?_, ?_, fun q mem => ?_, old.2.2⟩
          · rintro q (rfl | rfl | mem)
            · exact old.1 _ (.inl rfl)
            · exact (objectGap.mono_right (by region)).symm
            · exact old.1 _ (.inr mem)
          · rintro q (rfl | mem)
            · exact mine.symm
            · exact old.2.1 _ mem
          · obtain ⟨y, within, rfl⟩ := List.mem_map.mp mem
            exact nodes y within
        refine List.Pairwise.perm all ?_ fun gap => gap.symm
        exact ((perm.symm.map _).cons _).cons _
      distinct := (perm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, table.distinct⟩) }

end BtcLean.Impl.ISA.RV64.Chain
