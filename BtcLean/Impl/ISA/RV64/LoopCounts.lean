import BtcLean.Impl.ISA.RV64.LoopPassing
import BtcLean.Impl.ISA.RV64.LoopSave

/-!
  # Step counts a script on RV64

  At the end of a script Step clears the altstack, sets the two counters to zero and
  stores the index of the next script. Then it calls a function in some cases.

  Checked claims:
  * After these stores all is in place that Step needs later. The main stack and the
    list of scripts are the same.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap out : Memory} {link back : Word} {n : Nat}

/-- The stores of Step at the end of a script. -/
def counting (m : Memory) (vm : Word) (n : Nat) : Memory :=
  storeLE 8 (Execute.resetCounters m vm) (vm + 152) (word n)

/-- They change the number of opcodes and the two indices. -/
theorem counting_changes {vm : Word} : Changes (countWords vm) m (counting m vm n) := by
  refine .trans (.trans (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
    (.store (base := vm + 152) (size := 16) (off := 8) (.tail _ (.head _)) (by decide) ?_ _ _))
    (.store (base := vm + 152) (size := 16) (off := 0) (.tail _ (.head _)) (by decide)
      (BitVec.add_zero _).symm _ _)
  rw [BitVec.add_assoc]
  rfl

/-- The altstack belongs to the words of the default case. -/
theorem alt_advance {pl : Place} : ∀ q ∈ altWords pl, q ∈ advanceWords pl := fun q mem => by
  simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp [advanceWords]

/-- The facts after these stores. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.counts (h : Ready (j.under 256) w m)
    (top : 40 ≤ w.a.top) (code : StepCode j.p w.I m)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) (keeps : Keeps back j.pl.vm w.a.sp heap)
    (hold : Holding link j.pl.vm w.a.sp heap) (eq : out = counting heap j.pl.vm n) :
    Passing j w back link n (turnWords j.pl) (j.H.charge 24) m out ∧
      GoSpent j.H w.a.sp (altWords j.pl ++ countWords j.pl.vm) (j.H.charge 24) m out ∧
      (∀ x, Hits (j.pl.vm + 128, 24) x → out x = m x) ∧
      ∃ its, w.st.stack = its.map Item.bytes ∧
        Stacked j.p w.I out (j.pl.vm + 296) j.pl.main j.pl.rows its := by
  have own : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m :=
    fun q mem => h.advance_own q mem
  have own' : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 heap :=
    fun q mem => (own q mem).after spent.grown
  have h0 := (h.frames top code).after spent fun x mem q one =>
    (own q (alt_advance q one)).apart x mem
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m heap :=
    spent.wider alt_advance le_rfl
  have writes2 : Changes (countWords j.pl.vm) heap out := eq ▸ counting_changes
  have mine (q : Word × Nat) (mem : q ∈ countWords j.pl.vm) :
      q ∈ advanceWords j.pl := by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have spent2 : GoSpent j.H w.a.sp (countWords j.pl.vm) 0 heap out :=
    .changed (k := 136) (n := 88) h0.frame (writes2.mono fun q mem => .tail _ mem)
      (by have := h0.area.1; omega) (by decide) fun x at_ q one => owned_free (own' q (mine q one))
        at_
  have h2 := h0.after spent2 fun x mem q one => (own' q (mine q one)).apart x mem
  obtain ⟨keeps2, hold2⟩ := h0.words (writes2.mono fun q mem => .tail _ mem) (fun q mem => by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨376, rfl, show 376 + 8 ≤ 440 by decide⟩
    · exact ⟨152, rfl, show 152 + 16 ≤ 440 by decide⟩) keeps hold
  have total : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m out :=
    wide.trans (spent2.wider mine le_rfl)
  refine ⟨⟨h, h2, keeps2, hold2, advance_turn total,
    (h.stretch (turn_spent (advance_turn total))).1, (h.turn_kept (advance_turn total)).2,
    ?_, ?_, ?_⟩,
    (spent.wider (fun q mem => List.mem_append_left _ mem) le_rfl).trans
      (spent2.wider (fun q mem => List.mem_append_right _ mem) le_rfl),
    (h.advance_kept total).2, (h.advance_kept total).1⟩
  · rw [eq]
    exact Scan.read_eight _ _ _
  · refine (writes2.read fun r mem => ?_).trans none
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 376) (k := 8) (by decide) (by decide)
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 152) (k := 16) (by decide) (by decide)
  · rw [eq]
    simp (disch := decide) only [counting, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight, BitVec.ofNat_eq_ofNat]

end BtcLean.Impl.ISA.RV64.Loop
