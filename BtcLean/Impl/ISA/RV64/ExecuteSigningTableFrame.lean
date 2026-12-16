import BtcLean.Impl.ISA.RV64.ExecuteSigningTableReply

/-!
  # The measured writer spills and table extent

  Checked claims:
  * The link survives the two caller-slot writes.
  * All other changes stay inside the private stack and table.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}


variable {scratch : Memory} {d : State} {dst : Word}

private theorem spills (scratch : Memory) (d : State) :
    Scan.Framed (storeLE 8 (storeLE 8 d.mem (d.regs 2 + 8) (d.regs 10))
      (d.regs 2 + 16) (d.regs 11)) (writerSpills scratch d)
      0x7000 ((d.regs 2).toNat - 0x7000) := by
  intro a n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun k hk => gap k (by omega))]
    simp only [writerSpills, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- The visible effect of the external assertion preserves each read
outside private scratch, the two spills and the dynamic table. -/
theorem writerMemory_frame {a : Word} {n : Nat}
    (privateStack : DisjointRead 0x7000 ((d.regs 2).toNat - 0x7000) a n)
    (slots : DisjointRead (d.regs 2 + 8) 16 a n)
    (table : DisjointRead dst 32 a n) :
    readLE (writerMemory scratch d dst) a n = readLE d.mem a n := by
  rw [writerMemory, WriterTable.frame _ _ _ _ _ _ _ table,
    spills scratch d _ _ privateStack]
  have upper := slots.storeField 8 8 le_rfl
  rw [BitVec.add_assoc] at upper
  have lower : DisjointRead (d.regs 2 + 8) 8 a n := by simpa using slots.storeField 0 8 (by decide)
  erw [upper.read_store, lower.read_store]

/-- The private scratch stops below the incoming link. Both actual
argument spills and the original caller link are readable. -/
theorem writerMemory_slots
    (privateStack : DisjointRead 0x7000 ((d.regs 2).toNat - 0x7000) (d.regs 2) 24)
    (table : DisjointRead dst 32 (d.regs 2) 24) :
    let heap := writerMemory scratch d dst
    readLE heap (d.regs 2) 8 = readLE d.mem (d.regs 2) 8 ∧
    readLE heap (d.regs 2 + 8) 8 = d.regs 10 ∧
    readLE heap (d.regs 2 + 16) 8 = d.regs 11 := by
  have same : ∀ a n, DisjointRead 0x7000 ((d.regs 2).toNat - 0x7000) a n →
      DisjointRead dst 32 a n → readLE (writerMemory scratch d dst) a n =
        readLE (storeLE 8 (storeLE 8 d.mem (d.regs 2 + 8) (d.regs 10))
          (d.regs 2 + 16) (d.regs 11)) a n := by
    intro a n priv gap
    rw [writerMemory, WriterTable.frame _ _ _ _ _ _ _ gap, spills _ _ _ _ priv]
  have keep (k : Nat) (le : k + 8 ≤ 24) :=
    same _ _ (privateStack.field k 8 le) (table.field k 8 le)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero (d.regs 2)]
    rw [keep 0 (by decide)]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    simp
  · erw [keep 8 (by decide)]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact readLE_store64 ..
  erw [keep 16 (by decide), readLE_store64]

end BtcLean.Impl.ISA.RV64.Execute
