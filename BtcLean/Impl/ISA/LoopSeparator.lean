import BtcLean.Impl.ISA.LoopCells

/-!
  # The stores of OP_CODESEPARATOR

  btcd stores the position after the opcode in the engine. In a tapscript it
  also stores the number of the opcode in the record of the script path. This
  module does not depend on the architecture.

  Checked claim: after these stores the memory holds the state that the Script
  rule gives for OP_CODESEPARATOR.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CodeSeparator ExecState Opcode SigVersion)

/-- The memory after OP_CODESEPARATOR. -/
def separated (pl : Place) (next position : Nat) (m : Memory) : SigVersion → Memory
  | .tapscript => storeLE 4 (storeLE 8 m (pl.vm + 168) (word next)) (pl.tap + 24) (word position)
  | _ => storeLE 8 m (pl.vm + 168) (word next)

variable {j : Job} {v : Visit} {m : Memory}

/-- The record of the script path exists exactly in a tapscript. -/
theorem Mode.record {pl : Place} {op : UInt8} {version : SigVersion} (h : Mode m pl op version) :
    pl.tap ≠ 0 ↔ version = .tapscript := by
  cases version
  · exact ⟨fun ne => absurd h.1 ne, nofun⟩
  · exact ⟨fun ne => absurd h.1 ne, nofun⟩
  · exact ⟨fun _ => rfl, fun _ => h.1⟩

/-- A read of four stored bytes gives the low half of the word. -/
theorem read_four (m : Memory) (a w : Word) :
    readLE (storeLE 4 m a w) a 4 = (w.truncate 32).zeroExtend 64 := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

private theorem stored (h : Given j v m) :
    Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room { v.st with
      codeSeparator := some (CodeSeparator.executed v.next (UInt32.ofNat v.st.opcodePosition)
        (j.ctx.sigVersion = .tapscript)) } (separated j.pl v.next v.st.opcodePosition m
          j.ctx.sigVersion) ∧
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m
      (separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion) := by
  have size := h.holds.engine.size.2.2
  have next := h.next.2
  have place := h.position.2
  by_cases tap : j.ctx.sigVersion = .tapscript
  · have c8 : (cells j.pl v.conds v.room j.ctx.sigVersion)[8]? = some (j.pl.tap + 24, 4) := by
      rw [tap]
      rfl
    have far : DisjointRead (j.pl.tap + 24) 4 (j.pl.vm + 168) 8 :=
      (h.cells_apart c8 (k := 0) rfl (by decide)).reads
    have writes : Changes [(j.pl.vm + 168, 8), (j.pl.tap + 24, 4)] m
        (separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion) := by
      rw [tap]
      exact (Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
        (.store (off := 0) (.tail _ (.head _)) (by decide) (by simp) _ _)
    obtain ⟨spent, same, keep, owned⟩ := h.touched [0, 8] (by
      intro r mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨8, by simp, c8⟩) writes
    refine ⟨h.holds.rebuild [0, 8] same keep owned (.inl ⟨by decide, by decide, rfl⟩)
      (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩)
      (.inl ⟨by decide, rfl⟩) (.inr ⟨?_, next⟩) (.inr ?_), spent⟩
    · rw [tap]
      exact (far.read_store _ _).trans (Scan.read_eight _ _ _)
    · obtain ⟨line, _, left, range, seen, flag⟩ : TapHolds j.p v.I j.pl.tap v.st m .tapscript :=
        tap ▸ h.holds.tap
      have c9 : (cells j.pl v.conds v.room j.ctx.sigVersion)[9]? = some (j.pl.tap + 60, 4) := by
        rw [tap]
        rfl
      have old := read_first (keep 9 _ c9 (by decide))
        (h.holds.owned _ (List.mem_of_getElem? c9)).read.1 le_rfl
      have still := Taproot.read_kept (fun x own => (same.1 x own).2) (seen.mono fun _ s => s.2)
      have new : readLE (separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion)
          (j.pl.tap + 24) 4 = (UInt32.ofNat v.st.opcodePosition).toBitVec.zeroExtend 64 := by
        rw [tap]
        refine (read_four _ _ _).trans (congrArg _ (BitVec.eq_of_toNat_eq ?_))
        simp [word]
      rw [tap] at old still new ⊢
      exact ⟨line, new, old.trans left, range, seen, still.trans flag⟩
  · have plain : separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion =
        storeLE 8 m (j.pl.vm + 168) (word v.next) := by
      revert tap
      cases j.ctx.sigVersion <;> simp [separated]
    rw [plain]
    have writes : Changes [(j.pl.vm + 168, 8)] m (storeLE 8 m (j.pl.vm + 168) (word v.next)) :=
      .store (off := 0) (.head _) (by decide) (by simp) _ _
    obtain ⟨spent, same, keep, owned⟩ := h.touched [0] (by
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨0, by simp, rfl⟩) writes
    refine ⟨h.holds.rebuild [0] same keep owned (.inl ⟨by decide, by decide, rfl⟩)
      (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩)
      (.inl ⟨by decide, rfl⟩) (.inr ⟨Scan.read_eight _ _ _, next⟩) (.inr ?_), spent⟩
    · revert tap
      cases j.ctx.sigVersion <;> simp [TapHolds]

/-- The stores of OP_CODESEPARATOR give the state of the rule. -/
theorem Given.separate (h : Given j v m) (op : Opcode.ofByte v.op = .codeSeparator) :
    After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) 0
      (separated j.pl v.next v.st.opcodePosition m j.ctx.sigVersion) := by
  rw [(h.executed (by rw [op]; rfl)).2, op]
  exact Given.finish (stored h).2 (stored h).1

end BtcLean.Impl.ISA.Loop
