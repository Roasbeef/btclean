import BtcLean.Impl.ISA.RV64.EngineStackCall

/-!
  # RV64 stack headers in the Go engine

  The compiler emitted the same store sequence for both stack
  headers with different offsets and capacities. The constructor
  reloads the engine from its frame after each external call.

  Checked claims:
  * With the write barrier disabled each return installs a fresh
    pointer, length zero and the requested capacity.
  * With WITNESS off the next block skips witness setup.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The three linked stores write the stack pointer last. -/
def stackStores (m : Memory) (vm off ptr cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (vm + (off + 8)) 0)
    (vm + (off + 16)) cap) (vm + off) ptr

/-- Storing a stack header entirely inside the engine preserves
every read outside it. -/
theorem stackStores_framed (m : Memory) (vm off ptr cap : Word) (fits : off.toNat + 24 ≤ 440) :
    Framed m (stackStores m vm off ptr cap) vm 440 := by
  unfold stackStores
  iterate 3
    apply Framed.write
    · simp (config := { failIfUnchanged := false }) only [BitVec.toNat_add, BitVec.reduceToNat]
      omega
  exact fun _ _ _ => rfl

local macro "installStack " mapped:ident safe:ident rsp:ident slot:ident
    frame:ident top:ident write:ident aligned:ident barrier:ident flag:ident disabled:ident :
    tactic => `(tactic|
  (rv_block $mapped
   simp only [$rsp:term, $slot:term, store64]
   refine ⟨Spend.rvSlot $frame $top (by decide) (by decide) (by decide), ?_⟩
   iterate 2
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     rv_engine_store $mapped $safe
     simp (config := { failIfUnchanged := false }) only [store64]
   rename_i image both
   refine ⟨$barrier, ?_⟩
   erw [both _ _ $flag, ($disabled:term)]
   rw [ite_eq_left (by decide)]
   rv_block image
   refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
   exact ⟨_, .refl, rfl, $rsp, rfl, rfl, rfl⟩))

/-- The main stack receives the pointer returned in X10, with
length zero and capacity 1003. -/
theorem installMain (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (slot : readLE m (sp + 192) 8 = vm) (rsp : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1096, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1142 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = stackStores m vm 288 (r 10) 1003) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  installStack mapped safe rsp slot frame top write aligned barrier flag disabled

/-- The alternate stack receives the pointer returned in X10, with
length zero and capacity 1000. -/
theorem installAlt (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (slot : readLE m (sp + 192) 8 = vm) (rsp : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1160, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1206 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = stackStores m vm 320 (r 10) 1000) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  installStack mapped safe rsp slot frame top write aligned barrier flag disabled

/-- With WITNESS off the constructor bypasses the witness setup
call and proceeds to the tokenizer. -/
theorem skipWitness (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DataAccess p.readable vm 4) (off : readLE m vm 4 &&& 4096 = 0)
    (ptr : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1206, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1284 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr]
  refine ⟨flag, ?_⟩
  erw [off]
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine
