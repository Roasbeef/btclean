import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.RV64.WitnessStartList

/-!
  # The list of scripts with the witness script on RV64

  Checked claims:
  * The stores of verifyWitnessProgram change only the header of the list and the
    row of the new entry, and they have the values of a longer Go slice.
  * `Listed.kept`: the facts survive with the inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Loop (ScriptAt)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The list of the engine has moved from `table` to `arr`. It has one more entry,
the script. The header, the rows and the bytes of the script are inputs. -/
structure Listed (G : Ground) (J : Word → Prop) (table : Word) (count : Nat) (script : List UInt8)
    (arr : Word) (capacity : Nat) (text : Word) (size : Nat) (m : Memory) : Prop where
  /-- The header. -/
  header : NewEngine.SliceAt m (G.vm + 128) arr (word (count + 1)) (word capacity)
  /-- The new entry fits. -/
  room : count + 1 ≤ capacity
  /-- The header is an input from now on. -/
  fields : Span (fun x => G.I x ∨ J x) (G.vm + 128) 24
  /-- The new entry. -/
  entry : ScriptAt G.p (fun x => G.I x ∨ J x) m arr count text size script
  /-- The rows are inputs. -/
  records : Span (Seen G.p fun x => G.I x ∨ J x) arr (24 * (count + 1))
  /-- The old entries. -/
  old : ∀ i < count, ∀ x ∈ [(0 : Word), 8, 16],
    readLE m (arr + word (24 * i) + x) 8 = readLE G.start (table + word (24 * i) + x) 8
  /-- The rows and the script lie outside of the header. -/
  away : (∀ i < 24 * (count + 1), Outside [(G.vm + 128, 24)] (arr + word i)) ∧
    ∀ i < script.length, Outside [(G.vm + 128, 24)] (text + word i)

variable {G : Ground} {J K : Word → Prop} {table arr text vm row ptr len cap : Word}
  {count capacity size k : Nat} {script : List UInt8} {m heap : Memory}

/-- The facts survive with the inputs. -/
theorem Listed.kept (h : Listed G J table count script arr capacity text size m)
    (same : ∀ x, G.I x ∨ J x → (G.I x ∨ K x) ∧ heap x = m x) :
    Listed G K table count script arr capacity text size heap where
  header := by
    have at_ (o : Nat) (fits : o + 8 ≤ 24) :
        readLE heap (G.vm + 128 + word o) 8 = readLE m (G.vm + 128 + word o) 8 :=
      read_kept (fun x (mem : G.I x ∨ J x) => (same x mem).2)
        (h.fields.field o 8 fits)
    exact ⟨(at_ 0 (by decide)).trans h.header.1, (at_ 8 (by decide)).trans h.header.2.1,
      (at_ 16 (by decide)).trans h.header.2.2⟩
  room := h.room
  fields := h.fields.mono fun x mem => (same x mem).1
  entry := h.entry.kept same
  records := h.records.mono fun x s => ⟨s.1, (same x s.2).1⟩
  away := h.away
  old i lt x mem := by
    refine Eq.trans ?_ (h.old i lt x mem)
    have part (o : Nat) (fits : o + 8 ≤ 24) :
        readLE heap (arr + word (24 * i) + word o) 8 =
          readLE m (arr + word (24 * i) + word o) 8 := by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact read_kept (fun x (mem : G.I x ∨ J x) => (same x mem).2)
        ((h.records.mono fun _ s => s.2).field (24 * i + o) 8 (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact part 0 (by decide)
    · exact part 8 (by decide)
    · exact part 16 (by decide)

/-- The stores change the row and the header. -/
theorem listed_changes : Changes [(row, 24), (vm + 128, 24)] m (listed m vm row k ptr len cap) := by
  refine (((Changes.store (.tail _ (.head _)) (off := 8) (by decide) ?_ _ _).trans
    (Changes.store (.head _) (off := 8) (by decide) rfl _ _)).trans
      (Changes.store (.head _) (off := 16) (by decide) rfl _ _)).trans
        (Changes.store (.head _) (off := 0) (by decide) (BitVec.add_zero _).symm _ _)
  rw [BitVec.add_assoc]
  rfl

/-- The new row. -/
theorem listed_row : NewEngine.SliceAt (listed m vm row k ptr len cap) row ptr len cap := by
  have skip (d o : Nat) (gap : d + 8 ≤ o ∨ o + 8 ≤ d) (one : d ≤ 16) (two : o ≤ 16) (q : Memory)
      (v : Word) : readLE (storeLE 8 q (row + word d) v) (row + word o) 8 =
        readLE q (row + word o) 8 :=
    (Segwit.gap_disjoint (by omega) (by omega) (by omega)).read_store _ _
  have zero : row + word 0 = row := BitVec.add_zero _
  unfold NewEngine.SliceAt listed
  rw [show row + 0 = row from BitVec.add_zero _]
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩
  · have one := skip 0 8 (by decide) (by decide) (by decide)
    have two := skip 16 8 (by decide) (by decide) (by decide)
    rw [zero] at one
    exact (one _ _).trans ((two _ _).trans (Scan.read_eight _ _ _))
  · have one := skip 0 16 (by decide) (by decide) (by decide)
    rw [zero] at one
    exact (one _ _).trans (Scan.read_eight _ _ _)

/-- The header. -/
theorem listed_header (apart : DisjointRead row 24 (vm + 128) 24)
    (first : readLE m (vm + 128) 8 = arr) (last : readLE m (vm + 144) 8 = cap) {len' cap' : Word} :
    NewEngine.SliceAt (listed m vm row k ptr len' cap') (vm + 128) arr (word (k + 1)) cap := by
  have skip (d o : Nat) (inner : d + 8 ≤ 24) (fits : o + 8 ≤ 24) (q : Memory) (v : Word) :
      readLE (storeLE 8 q (row + word d) v) (vm + 128 + word o) 8 =
        readLE q (vm + 128 + word o) 8 :=
    ((apart.storeField d 8 inner).field o 8 fits).read_store _ _
  have all (o : Nat) (fits : o + 8 ≤ 24) :
      readLE (listed m vm row k ptr len' cap') (vm + 128 + word o) 8 =
        readLE (storeLE 8 m (vm + 136) (word (k + 1))) (vm + 128 + word o) 8 := by
    unfold listed
    have := skip 0 o (by decide) fits (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 136) (word (k + 1)))
      (row + 8) len') (row + 16) cap') ptr
    rw [show row + word 0 = row from BitVec.add_zero _] at this
    exact this.trans ((skip 16 o (by decide) fits _ _).trans (skip 8 o (by decide) fits _ _))
  have one := all 0 (by decide)
  have two := all 8 (by decide)
  have three := all 16 (by decide)
  rw [show vm + 128 + word 0 = vm + 128 from BitVec.add_zero _] at one
  rw [show vm + 128 + word 8 = vm + 136 from BitVec.add_assoc _ _ _] at two
  rw [show vm + 128 + word 16 = vm + 144 from BitVec.add_assoc _ _ _] at three
  unfold NewEngine.SliceAt
  rw [show vm + 128 + 0 = vm + 128 from BitVec.add_zero _,
    show vm + 128 + 8 = vm + 136 from BitVec.add_assoc _ _ _,
    show vm + 128 + 16 = vm + 144 from BitVec.add_assoc _ _ _, one, two, three]
  refine ⟨?_, Scan.read_eight _ _ _, ?_⟩
  · rw [← first]
    simp (disch := decide) only [DisjointRead.read_field]
  · rw [← last]
    simp (disch := decide) only [DisjointRead.read_field]

end BtcLean.Impl.ISA.RV64.WitnessStart
