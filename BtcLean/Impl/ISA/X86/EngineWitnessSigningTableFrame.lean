import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableReply

/-!
  # The assertion's bounded memory effect

  Checked claims:
  * The two argument words and the saved return link survive.
  * Reads outside the created table and callee frame are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The assertion service touches the private stack and both
argument slots above the caller link. The 32-byte method table is
its only visible allocation. -/
def WriterFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (shaScratch driverSP + 24) a n →
    DisjointRead writerPtr 32 a n → readLE heap a n = readLE m a n

/-- A complete word above both spill slots and below the table
is preserved, including all eight bytes of the digest pointer. -/
theorem WriterFrame.read {addr : Word} {len : Nat} (frame : WriterFrame m heap)
    (lo : (driverSP + 24).toNat ≤ addr.toNat)
    (hi : addr.toNat + len ≤ writerPtr.toNat) : readLE heap addr len = readLE m addr len := by
  have base : (0x7000 : Word).toNat + (shaScratch driverSP + 24) = (driverSP + 24).toNat :=
    by decide
  exact frame _ _ (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (.inr hi))

/-- Each visible write stays within the stated ranges, including the
two measured argument spill slots and the runtime-created table. -/
theorem WriterRequest.frame (req : WriterRequest z d) (scratch : Memory) :
    WriterFrame d.mem (writerMemory scratch d) := by
  intro a n stack table
  have privateArea : DisjointRead 0x7000 (shaScratch driverSP) a n :=
    stack.storeField 0 _ (by omega)
  have spills : DisjointRead driverSP 24 a n :=
    stack.storeField (shaScratch driverSP) 24 le_rfl
  rw [writerMemory, WriterTable.frame _ _ _ _ _ _ _ table, writerSpills, req.caller.1,
    clobber_frame _ _ _ _ _ privateArea]
  erw [(spills.storeField 16 8 (by decide)).read_store,
    (spills.storeField 8 8 (by decide)).read_store]

/-- The original CALL and the service together obey the same
bounds, since the pushed link is already inside the stack range. -/
theorem WriterRequest.combined (req : WriterRequest z d) (scratch : Memory) :
    WriterFrame z.mem (writerMemory scratch d) := by
  intro a n stack table
  rw [req.frame scratch _ _ stack table, req.mem]
  exact DisjointRead.read_store (stack.storeField (shaScratch driverSP) 8 (by omega)) _ _

/-- Neither the private stack nor the fresh table touches the link
or either of the two argument words. -/
theorem WriterRequest.slots (req : WriterRequest z d) (scratch : Memory) :
    let out := writerMemory scratch d
    readLE out driverSP 8 = btcdAMD64DoubleHashRawBase + 140 ∧
    readLE out (driverSP + 8) 8 = d.regs 0 ∧
    readLE out (driverSP + 16) 8 = d.regs 3 := by
  dsimp only [writerMemory, writerSpills]
  rw [req.caller.1]
  have table := WriterTable.frame
  have stack := clobber_frame
  unfold Framed at table stack
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [table, stack]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [DisjointRead.read_store, readLE_store64, req.mem, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
