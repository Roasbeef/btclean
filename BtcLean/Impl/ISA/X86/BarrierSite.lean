import BtcLean.Impl.ISA.X86.BarrierResult
import BtcLean.Impl.ISA.BarrierFrame
import BtcLean.Impl.ISA.RV64.Call

/-!
  # The x86-64 Go barrier at its caller

  Checked claims:
  * The state reached by a call to either stub suffices to instantiate
    the linked reservation proof with its actual register file.
  * The returned slots fit in the buffer and the protected caller
    bytes survive both the native path and the mapped flush.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead Apart readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.Barrier (Area Buffer Private selected selected_range request first)

/-- The mapped images, live regions and runtime obligations at an actual
reservation call. The register file and memory come from the call site. -/
structure Site (three : Bool) (respond : State → Option State) (protect live : Word → Prop)
    (machine p start limit : Word) (s : State) : Prop where
  /-- The selected entry is mapped. -/
  image : Mapped (entry three) (stub three) s.mem
  /-- The common reservation routine is mapped. -/
  mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier s.mem
  /-- The flush wrapper is mapped. -/
  wrapper : Mapped btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI s.mem
  /-- The caller protects the helper text. -/
  code : Span protect btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size
  /-- The caller protects the flush entry. -/
  flush : Span protect btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI.size
  /-- The wrapper must preserve the helper's live stack words. -/
  stack : Span live (frame (s.regs 4)) 128
  /-- The processor and both bounds follow from the running goroutine. -/
  buffer : Buffer s.mem (frame (s.regs 4) - 8) 128 (s.regs 14) machine p start limit
  /-- The cursor is in the buffer, including its exclusive end. -/
  valid : (first p).toNat ≤ start.toNat ∧ start.toNat ≤ limit.toNat
  /-- Adding the request cannot overflow the comparison. -/
  nowrap : start.toNat + (request three).toNat < 2 ^ 64
  /-- The buffer accommodates a full request after a flush. -/
  room : (first p).toNat + (request three).toNat ≤ limit.toNat
  /-- Runtime writes avoid the protected caller bytes. -/
  area : Area protect live (frame (s.regs 4) - 8) 128 p
    (selected three p start limit) (request three).toNat
  /-- The call pushes its link below all protected caller bytes. -/
  link : Private protect (s.regs 4) 8
  /-- The cursor write cannot overwrite the saved link. -/
  slot : Apart (p + 0x2550) (s.regs 4) 8
  /-- A mapped flush needs a response only on insufficient space. -/
  runtime : limit.toNat < start.toNat + (request three).toNat →
    Runtime respond live s (frame (s.regs 4) - 8) (s.regs 14) machine p start limit

variable {three : Bool} {respond : State → Option State} {protect live : Word → Prop}
  {machine p start limit : Word} {s : State}

/-- With the entry PC and Go zero vector supplied by the caller,
the linked stub returns in bounds and keeps the caller's protected bytes. -/
theorem Site.run (site : Site three respond protect live machine p start limit s)
    (pc : s.pc = entry three) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    Run (FlushCall respond) s (fun t =>
      Returned live (put s.regs 11 (request three)) s.mem p
        (selected three p start limit) s.fsBase t ∧
      Keeps protect s.mem t.mem ∧
      (first p).toNat ≤ (t.regs 11).toNat ∧
      (t.regs 11).toNat + (request three).toNat ≤ limit.toNat) := by
  obtain ⟨base, r, f, m, fs⟩ := s
  change base = _ at pc
  subst base
  have reserve := returns (r := r) (fs := fs) three f site.image lo hi site.mapped
    (site.area.stack.apart site.code) (site.area.cursor.apart site.code)
    site.buffer site.slot site.nowrap site.room site.wrapper (site.area.stack.apart site.flush)
    (site.code.mono site.area.cover) site.stack site.runtime
  apply WithCalls.map reserve
  intro t ret
  refine ⟨ret, site.area.keeps ret.2.2.2.2.2.2.2.2, ?_⟩
  rw [ret.2.2.2.1]
  exact selected_range three site.valid.1 site.room

end BtcLean.Impl.ISA.X86.Barrier
