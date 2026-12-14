import BtcLean.Impl.ISA.X86.EngineWitnessEqualEncoding

/-!
  # Following the x86-64 equality branch with a fresh byte

  Checked claims:
  * The handler requests the actual one-byte descriptor and
    resumes at +142, then writes one to its new allocation.
  * Rejoining the common push code needs no assumption about
    the result of comparing the two operands.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {s t : State} {pk : List UInt8}

/-- A match reaches the linked one-byte allocation with the actual
type and link and writes a canonical true item in that allocation. -/
theorem Compared.oneIn
    (run : Compared v s) (code : EqualCode v.mem)
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (prior : Core.Heap.Preserved live old 296 m v.mem)
    (hit : (s.regs 0).truncate 8 = 1) :
    ∃ out, Encoded true s out := by
  have kept := run.kept prior
  have image := Eval.preserve run.trace code.equal.1 code.equal.2.1
  obtain ⟨_, pc, rsp, bp, g, _, lo, hi, _⟩ := run
  have raw := equalTrue (f := s.flags) (fs := s.fsBase) image code.equal.2.1
    (writable (by decide) (by decide)) rsp hit
  rw [← pc] at raw
  obtain ⟨_, req, path, addr, top, base, th, seg, l, r, arg, mem⟩ := raw
  have hold : Core.Heap.Preserved live old 296 m req.mem := by
    intro a n held gap
    have away : DisjointRead (equalFrame + 288) 8 a n :=
      outside (by decide) (by decide) held gap
    rw [mem, away.read_store, kept a n held gap]
  have link : readLE req.mem (req.regs 4) 8 = btcdAMD64OpcodeEqualBase + 142 := by
    rw [top, mem]
    exact readLE_store64 ..
  have array := (equalCodeIn ok).truth.after hold
  have byte := (DigestLayout.typesIn ok).2.after hold
  have typ := TrueInfo.amd64 array.1 byte.1
  let back := resume req (window 6) (storeLE 1 req.mem (window 6) 0)
  have reply : TrueReply req back := by
    refine ⟨(DigestLayout.setupIn ok).allocator.after hold, ?_, ?_, byte.2.1, ?_, ?_,
      trueResumes req, ?_, rfl, rfl⟩
    · rw [arg]
      exact typ
    · rw [arg]
      exact array.2.1
    · rw [top]
      exact readable (by decide)
    · apply ite_eq_left
      exact ⟨addr, link, arg, by rw [arg, typ.size]⟩
    rw [top]
    exact trueSpace
  have ret := reply.abi.1.trans link
  have body := (equalCodeIn ok).equal.after hold
  have fresh := trueSpace.2.1
  have resumed := body.1.afterStore 1 0 (missesText fresh body.2.1)
  have ready := equalByte (f := back.flags) (fs := back.fsBase) (r := back.regs)
    resumed body.2.1 fresh reply.pointer
  rw [← ret, ← reply.written] at ready
  obtain ⟨_, t, store, dest, sp, frame, thread, fs, low, high, len, ptr, output⟩ := ready
  obtain ⟨_, stack, saved, goroutine, tls, z, z', _⟩ := reply.abi
  refine ⟨t, ⟨req, back, path, addr, reply, ret, store⟩, dest,
    ⟨?_, frame.trans (saved.trans (base.trans bp))⟩,
    ⟨thread.trans (goroutine.trans (th.trans g)), fs.trans (tls.trans seg)⟩,
    ⟨low.trans (z.trans (l.trans lo)), high.trans (z'.trans (r.trans hi))⟩, ⟨len, ptr⟩, ?_⟩
  · rw [sp, stack, top]
    rfl
  rw [output, reply.written, mem]
  rfl

/-- The original loader supplies the same reads on zero-filled memory. -/
theorem Compared.one
    (run : Compared v s) (code : EqualCode v.mem)
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true)
    (prior : Core.Heap.Preserved live old 296 (DigestLayout.memory i count sig pk) v.mem)
    (hit : (s.regs 0).truncate 8 = 1) :
    ∃ out, Encoded true s out :=
  Compared.oneIn run code (.stock ok) prior hit

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
