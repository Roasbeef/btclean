import BtcLean.Impl.ISA.X86.ExecuteCloneFields

/-!
  # The input record request with the local header intact

  Checked claims:
  * The third allocation request carries the input count and keeps
    the two table addresses, four bounds, version and locktime.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The helper saves the input length below the two headers and
places the continuation at the bottom of the frame. -/
def cloneRequestMem (m : Memory) (sp tx out : Word) : Memory :=
  let header := cloneHeaderMem m sp tx out
  storeLE 8 (storeLE 8 header (sp + 40) (readLE m (tx + 16) 8)) sp
    (btcdAMD64ShallowCopyTxBase + 266)

/-- Both new words lie below the eight local fields. -/
theorem cloneRequest_fields {tx out : Word} (gap : DisjointRead sp 256 tx 64) :
    CloneFields m (cloneRequestMem m sp tx out) sp tx out := by
  have putLink (heap : Memory) (v : Word) : storeLE 8 heap sp v =
      storeLE 8 heap (sp + 0) v := by rw [show sp + 0 = sp from BitVec.add_zero _]
  unfold cloneRequestMem
  dsimp only
  rw [putLink]
  unfold CloneFields
  simp (disch := decide) only [DisjointRead.read_field]
  exact cloneFields gap

/-- The checked path constructs the entire local and calls the input
record allocator with the source count as both requested bounds. -/
theorem cloneRequest {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0)
    (savedTx : readLE m (sp + 248#64) 8 = tx)
    (read : UserSpan p.readable tx 64) (gap : DisjointRead sp 256 tx 64) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 122, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = 0xa59f80 ∧ t.regs 3 = readLE m (tx + 16) 8 ∧
      t.regs 1 = readLE m (tx + 16) 8 ∧
      t.mem = cloneRequestMem m sp tx (r 0) ∧ CloneFields m t.mem sp tx (r 0)) := by
  obtain ⟨init, s, run, pc, dx, top', bp, g, tls, low, high, header⟩ :=
    cloneBuild (f := f) (fs := fs) mapped ex write stack top lo hi savedTx read gap
  have source : DisjointRead (sp + 136) 64 (tx + 16) 8 :=
    (gap.storeField 136 64 (by decide)).field 16 8 (by decide)
  have n : readLE s.mem (s.regs 2 + 16) 8 = readLE m (tx + 16) 8 := by
    rw [header, dx, cloneHeader_frame _ _ source]
  obtain ⟨_, t, call, target, sp', bp', g', tls', l, h, kind, len, cap, mem⟩ :=
    cloneRows (r := s.regs) (f := s.flags) (fs := s.fsBase)
      (Eval.preserve run mapped ex) ex write (by rw [dx]; exact read.field 16 8 (by decide)) top'
  rw [← pc] at call
  rw [n] at len cap mem
  rw [header] at mem
  refine ⟨init, t, run.trans call, target, sp', bp'.trans bp, g'.trans g, tls'.trans tls,
    l.trans low, h.trans high, kind, len, cap, mem, ?_⟩
  rw [mem]
  exact cloneRequest_fields gap

end BtcLean.Impl.ISA.X86.Execute
