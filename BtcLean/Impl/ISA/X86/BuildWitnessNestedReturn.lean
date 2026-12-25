import BtcLean.Impl.ISA.X86.BuildWitnessNestedStore
import BtcLean.Impl.ISA.X86.CanonicalPushReturn

/-!
  # btcd's buildWitnessProgram finds a witness program inside P2SH on x86-64

  The input script is one direct push of the redeem script, and the redeem script is
  a witness program. The input script has at least 8 bytes. This covers every P2WPKH
  and P2WSH program.

  Checked claims:
  * The helper calls the runtime three times and returns a nil error.
  * It stores the version and the program in the engine.
  * It keeps all protected bytes outside its stack area.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.BuildWitness (stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {respond : State → Option State}
  {sp vm data ptr cap ra : Word} {bytes sig program : List UInt8} {ver : Nat} {s : State}

/-- For a P2SH input whose input script is the direct push of a witness program,
buildWitnessProgram stores the program in the engine and returns a nil error. -/
theorem returns_nested (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (found : Script.witnessProgram? (FinalData.last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (wide : 8 ≤ sig.length)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (nested : NestedCode p R sp s.mem)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (safe : DisjointRead (lowest sp) 457 (vm + 82) 1) (marker : UserSpan p.readable (vm + 82) 1)
    (marked : readLE s.mem (vm + 82) 1 = 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec)
    (given : Span R ptr sig.length) (barrier : Span R btcdAMD64Barrier 4)
    (object : UserSpan p.writable vm 440) (apart : DisjointRead vm 440 (frame sp) 161)
    (away : DisjointRead vm 440 btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (clear : DisjointRead vm 440 btcdAMD64Barrier 4)
    (runtime : CanonicalPush.Runtime p (helperLive R sp) respond (pushFrame sp) (s.regs 14)
      s.fsBase (ptr + 1) (FinalData.last sig).data.length s) :
    ∃ t, CanonicalPush.Via p respond (pushFrame sp) (s.regs 14) s.fsBase (ptr + 1)
        (FinalData.last sig).data.length s t ∧
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      ∃ (c : Word) (mid : Memory), (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
        Preserved R (lowest sp) 457 s.mem mid ∧
        t.mem = stored mid vm (word ver) (ptr + 3) (word program.length) c := by
  have few := Program.size found
  have total : sig.length = (FinalData.last sig).data.length + 1 := by
    have := congrArg List.length single
    simpa using this
  have some' : sig ≠ [] := by
    rintro rfl
    simp at wide
  -- the search for the last push
  obtain ⟨_, u, first, heap, opening, here, no, mark⟩ := enter pc stack dest engine start size most
    lock len lo hi bound hash code access read write safe marked script outside contents
  have now := code.after access.write opening
  have env := access.after opening
  obtain ⟨_, v, one, at₁, yes⟩ := here.scan no now env read write marker mark some' pushes
  obtain ⟨_, x, two, at₂, slice⟩ := at₁.take yes now env read write some' pushes
  have bounds := slice.2.1
  have limit := slice.2.2.1
  obtain ⟨_, y, three, pc₃, top₃, g₃, fs₃, l₃, h₃, x0, x3, link₃, framed, kept, held⟩ :=
    at₂.asks slice found single now env read write
  generalize x.regs 1 = c at bounds limit held
  have trace := first.trans (one.trans (two.trans three))
  have deep := env.after framed
  have code₃ := (nested.after (of_framed opening)).after (of_framed framed)
  have top := pushFrame_top sp
  have low {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 457 a n) :
      DisjointRead (pushFrame sp) 104 a n := gap.storeField 216 104 (by decide)
  have second : UserSpan p.readable (ptr + 1) (FinalData.last sig).data.length :=
    deep.script.field 1 _ (by omega)
  -- the push of the redeem script
  obtain ⟨t, via, pc₄, top₄, bp₄, g₄, fs₄, l₄, h₄, count, nil, room, copy, same⟩ :=
    CanonicalPush.returns_push (Q := helperLive R sp) (b := pushFrame sp) (g := s.regs 14)
      (fs := s.fsBase) (src := ptr + 1) (ra := btcdAMD64BuildWitnessProgramBase + 372)
      (bytes := (FinalData.last sig).data) (respond := respond) pc₃ (top₃.trans top.symm)
      (by rw [top]; exact link₃) (by decide) x0 x3 g₃ fs₃ l₃ h₃ (by omega) code₃.push
      (deep.read.field 216 104 (by decide)) (deep.write.field 216 104 (by decide)) deep.guard
      (by
        have := deep.deep (off := 296) (by decide)
        rwa [(lowest_at sp).2.1, ← top] at this)
      second ((given.field 1 _ (by omega)).mono fun _ => .inl)
      ((low deep.tables.1).field 1 _ (by omega))
      (by
        intro i lt
        have at_ := deep.contents (1 + i) (by omega)
        have same : (FinalData.last sig).data[i] = sig[1 + i] := by
          have := List.getElem_of_eq single (i := 1 + i) (by omega)
          rw [this]
          simp only [Nat.add_comm 1 i, List.getElem_cons_succ]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl) (runtime.after trace)
  have fourth : Preserved R (lowest sp) 457 y.mem t.mem := fun a n alive gap =>
    same a n (alive.mono fun _ => .inl) (low gap)
  have kept' := (of_framed (live := R) opening).trans ((of_framed framed).trans fourth)
  have high := High.pushed (by have := write.1; omega) same
  have frame_low {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 457 a n) :
      DisjointRead (frame sp) 161 a n := by
    have := gap.storeField 296 161 (by decide)
    rwa [show lowest sp + BitVec.ofNat 64 296 = frame sp from (lowest_at sp).2.1] at this
  rw [← total] at count room
  have differ : ptr ≠ t.regs 0 := by
    intro eq
    have gap := room.apart ((given.mono fun _ => .inl).mono fun _ => .inl) 0 (by omega)
    rw [eq, BitVec.add_comm (t.regs 0), BitVec.add_sub_cancel] at gap
    change sig.length ≤ 0 at gap
    omega
  -- the comparison and the stores
  obtain ⟨last, out, rest, dec, step, pc₅, top₅, bp₅, g₅, fs₅, l₅, h₅, zero, zero', mid, only,
      mem⟩ :=
    nested_store (R := R) (sig := sig) (redeem := (FinalData.last sig).data) (program := program)
      (ver := ver) (c := c) (vm := vm) (cap := cap) (bp := s.regs 5) (ra := ra) pc₄
      (top₄.trans (by rw [← top, BitVec.add_assoc]; rfl)) nil count l₄ h₄ (kept.high high)
      (held.high high) single wide found (nested.after kept') read write canonical access.script
      (frame_low access.tables.1)
      (fun i lt => (kept'.byte given access.tables.1 lt).trans (access.contents i lt)) room.1.2.1
      (by
        have := room.2.2.storeField 80 8 (by decide)
        rwa [show pushFrame sp + BitVec.ofNat 64 80 = frame sp from top] at this)
      differ (fun i lt => (copy i (by rw [← single]; exact lt)).trans (by
        congr 1
        exact (List.getElem_of_eq single lt).symm)) object apart away access.barrier
      ((kept' _ _ barrier access.flag).trans access.disabled) clear (frame_low access.flag)
  obtain ⟨op, item, eq, -⟩ := Program.parts found
  have shape : (FinalData.last sig).data.length = program.length + 2 := by rw [eq]; rfl
  refine ⟨out, (via.append (rest.tail step)).prepend trace, pc₅, top₅, bp₅, g₅.trans g₄,
    fs₅.trans fs₄, l₅, h₅, zero, zero', c + -2, mid, ?_, kept'.trans (of_framed ?_), mem⟩
  · have less : (c + -2).toNat = (2 ^ 64 - 2 + c.toNat) % 2 ^ 64 := by
      rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub]
      rfl
    omega
  · intro a n gap
    exact only a n (frame_low gap)

end BtcLean.Impl.ISA.X86.BuildWitness
