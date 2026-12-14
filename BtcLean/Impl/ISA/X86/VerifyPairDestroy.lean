import BtcLean.Impl.ISA.X86.VerifyRelease

/-!
  # Two iterations of the x86-64 main stack destructor

  After the first payload delete the cursor advances by 24 bytes.
  The taken loop edge reaches the second header, then the final
  advance ends the loop.

  Checked claims:
  * The first response reaches the second payload load.
  * The last advance requests release of the entire 48-byte array.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

/-- The cursor advances from the first item to the second.
The nonnull data pointer reaches the payload delete setup. -/
theorem destroySecond (mapped : Mapped base part m)
    (leave : Leaving sp array (array + 48) ok r) (atItem : r 14 = array)
    (read : UserSpan p.readable (array + 24) 24)
    (value : readLE m (array + 24) 8 = address) (nz : address ≠ 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 798, r, f, m, fs⟩ (fun t =>
      t.pc = base + 776 ∧ t.fsBase = fs ∧ t.mem = m ∧
      Leaving sp array (array + 48) ok t.regs ∧ t.regs 14 = array + 24 ∧
      t.regs 7 = address) := by
  have last := leave.2.2.2.1
  x86_block mapped
  rw [atItem, last, ite_eq_left (by simp)]
  x86_block mapped
  simp only [VectorFrame.zeroAdd, VectorFrame.addZero, value, beq_iff_eq, ite_eq_right nz]
  exact ⟨by simpa using read.field 0 8 (by decide), (ex.2 776 (by decide +kernel)).1,
    _, .refl, rfl, rfl, rfl, leave, rfl, rfl⟩

/-- Finishing the second iteration reaches the linked delete with
the base of the allocation and the actual 48-byte capacity. -/
theorem dropPair (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp array (array + 48) ok r)
    (atItem : r 14 = array + 24) (nonnull : array ≠ 0)
    (limit : readLE m (sp + 2000#64) 8 = array + 48)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 798, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 836 array 48 m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 12 = answer ok) :=
  dropArray mapped access write leave (by rw [atItem, BitVec.add_assoc]; rfl)
    nonnull limit target ex

end BtcLean.Impl.ISA.X86.Verify
