import BtcLean.Impl.ISA.RV64.NewEngine

/-!
  # Clearing the RV64 Go engine

  The linked constructor writes the entire engine before installing
  its fields. Each iteration clears 64 bytes. The last 56 bytes are
  cleared after the loop, so no allocator zeroing premise is needed.

  Checked claims:
  * Two adjacent zero stores have the same effect as one wider store.
  * The loop terminates after six iterations and clears 440 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {a : Word} {i k : Nat}

/-- Clearing adjacent ranges without wrapping the total length
clears their concatenation and leaves all other bytes unchanged. -/
theorem clear_adjacent (m : Memory) (a : Word) (i k : Nat) (fits : i + k ≤ 2 ^ 64) :
    storeLE k (storeLE i m a 0) (a + BitVec.ofNat 64 i) 0 = storeLE (i + k) m a 0 := by
  funext x
  have sub : x - (a + BitVec.ofNat 64 i) = (x - a) - BitVec.ofNat 64 i := by
    rw [BitVec.sub_sub]
  simp only [storeLE, sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have bound := (x - a).isLt
  split_ifs <;> first | rfl | omega | simp

private theorem image {n : Nat}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (safe : DisjointRead a n btcdRV64NewEngineBase btcdRV64NewEngine.size) :
    Mapped btcdRV64NewEngineBase btcdRV64NewEngine (storeLE n m a 0) :=
  mapped.afterStore n 0 safe

private theorem more {n width : Nat} {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (safe : DisjointRead a width btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (fits : n ≤ width)
    (run : Mapped btcdRV64NewEngineBase btcdRV64NewEngine (storeLE n m a 0) →
      CheckedArrives p ⟨addr, r, storeLE n m a 0⟩ post) :
    CheckedArrives p ⟨addr, r, storeLE n m a 0⟩ post :=
  run (image mapped (fun j hj => fits.trans (safe j hj)))

local macro "nextWord " mapped:ident safe:ident write:ident aligned:ident ptr:ident : tactic =>
  `(tactic|
    (apply more $mapped $safe (by decide)
     intro current
     rv_block current
     simp only [$ptr:term, store64]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     erw [clear_adjacent _ _ _ 8 (by decide)]))

private theorem chunk (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead a 64 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable a 64) (aligned : a.toNat % 8 = 0)
    (ptr : r 10 = a) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 236, r, storeLE 8 m a 0⟩ (fun t =>
      t.pc = (if r 6 != a + 64 then btcdRV64NewEngineBase + 232 else btcdRV64NewEngineBase + 272) ∧
      t.regs = put r 10 (a + 64) ∧ t.mem = storeLE 64 m a 0) := by
  iterate 7 nextWord mapped safe write aligned ptr
  apply more mapped safe (by decide)
  intro current
  rv_block current
  simp only [ptr]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem pass (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead (r 10) 64 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable (r 10) 64) (aligned : (r 10).toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 232, r, m⟩ (fun t =>
      t.pc = (if r 6 != r 10 + 64 then btcdRV64NewEngineBase + 232
        else btcdRV64NewEngineBase + 272) ∧
      t.regs = put r 10 (r 10 + 64) ∧ t.mem = storeLE 64 m (r 10) 0) := by
  rv_block mapped
  refine ⟨⟨aligned, by simpa using write.field 0 8 (by decide)⟩, ?_⟩
  exact chunk mapped ex safe write aligned rfl

private theorem tail (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead a 56 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable a 56) (aligned : a.toNat % 8 = 0)
    (ptr : r 10 = a) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 272, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 300 ∧ t.regs = r ∧ t.mem = storeLE 56 m a 0) := by
  rv_block mapped
  simp only [ptr, store64]
  refine ⟨⟨aligned, by simpa using write.field 0 8 (by decide)⟩, ?_⟩
  iterate 6 nextWord mapped safe write aligned ptr
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem start (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead (r 10) 64 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable (r 10) 64) (aligned : (r 10).toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 226, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 232 ∧ t.regs 5 = r 10 ∧ t.regs 6 = r 10 + 384 ∧
      t.regs 10 = r 10 + 64 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 64 m (r 10) 0) := by
  rv_block mapped
  refine ⟨⟨aligned, by simpa using write.field 0 8 (by decide)⟩, ?_⟩
  obtain ⟨t, path, pc, regs, mem⟩ :=
    chunk (r := put (put r 5 (r 10)) 6 (r 10 + 384)) mapped ex safe write aligned rfl
  refine ⟨t, path, ?_, ?_, ?_, ?_, ?_, ?_, mem⟩
  · simpa [put_apply] using pc
  all_goals rw [regs]; rfl

private theorem blocks (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead a 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable a 440) (aligned : a.toNat % 8 = 0)
    (i : Nat) {r : Nat → Word} (le : i ≤ 384) (mul : i % 64 = 0)
    (dst : r 5 = a) (stop : r 6 = a + 384) (ptr : r 10 = a + BitVec.ofNat 64 i) :
    CheckedArrives p
      ⟨if i = 384 then btcdRV64NewEngineBase + 272 else btcdRV64NewEngineBase + 232,
        r, storeLE i m a 0⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 300 ∧ t.regs 5 = a ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.mem = storeLE 440 m a 0) := by
  have bound := write.1
  have align : (a + BitVec.ofNat 64 i).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have now := image (n := i) mapped
    (fun j hj => le.trans ((by decide : 384 ≤ 440).trans (safe j hj)))
  by_cases done : i = 384
  · rw [ite_eq_left done]
    obtain ⟨t, path, pc, reg, mem⟩ :=
      tail now ex (safe.storeField i 56 (by omega)) (write.field i 56 (by omega)) align ptr
    rw [clear_adjacent _ _ _ _ (by omega), done] at mem
    refine ⟨t, path, pc, ?_, ?_, ?_, mem⟩ <;> rw [reg]
    exact dst
  rw [ite_eq_right done]
  obtain ⟨⟨pc, regs, heap⟩, path, dest, change, mem⟩ :=
    pass (r := r) now ex (by rw [ptr]; exact safe.storeField i 64 (by omega))
      (by rw [ptr]; exact write.field i 64 (by omega)) (by rw [ptr]; exact align)
  dsimp only at dest change mem
  subst pc regs heap
  have add : r 10 + 64 = a + BitVec.ofNat 64 (i + 64) := by
    rw [ptr, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have stepPC : (if r 6 != r 10 + 64 then btcdRV64NewEngineBase + 232
      else btcdRV64NewEngineBase + 272) =
      (if i + 64 = 384 then btcdRV64NewEngineBase + 272 else btcdRV64NewEngineBase + 232) := by
    rw [stop, add]
    have eq : a + 384 = a + BitVec.ofNat 64 (i + 64) ↔ i + 64 = 384 := by
      rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      change 384 = (i + 64) % 2 ^ 64 ↔ _
      omega
    simp only [bne_iff_ne, ne_eq, eq, ite_not]
  rw [stepPC, ptr, clear_adjacent _ _ _ _ (by omega)] at path
  rw [ptr] at add
  obtain ⟨t, run, pc, base, top, thread, mem⟩ :=
    blocks (r := put r 10 (a + BitVec.ofNat 64 i + 64)) mapped ex safe write aligned (i + 64)
      (by omega) (by omega) dst stop add
  exact ⟨t, path.trans run, pc, base, top, thread, mem⟩
termination_by 384 - i
decreasing_by omega

/-- On return from newobject, the linked stores clear the entire
440-byte engine. The original pointer is in X5 and the next load
reads the flag spill. SP and the goroutine register are unchanged. -/
theorem clearEngine (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead (r 10) 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable (r 10) 440) (aligned : (r 10).toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 226, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 300 ∧ t.regs 5 = r 10 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.mem = storeLE 440 m (r 10) 0) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, dst, stop, ptr, top, thread, mem⟩ :=
    start mapped ex (fun j hj => le_trans (by decide : 64 ≤ 440) (safe j hj))
      (by simpa using write.field 0 64 (by decide)) aligned
  dsimp only at dest dst stop ptr top thread mem
  subst pc heap
  obtain ⟨t, run, addr, base, rsp, g, zero⟩ :=
    blocks mapped ex safe write aligned 64 (by decide) (by decide) dst stop ptr
  exact ⟨t, path.trans run, addr, base, rsp.trans top, g.trans thread, zero⟩

end BtcLean.Impl.ISA.RV64.NewEngine
