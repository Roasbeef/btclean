import BtcLean.Impl.ISA.Spend.ScriptDeletion
import BtcLean.Impl.ISA.X86.CheckSigDeleteAsk
import BtcLean.Impl.ISA.X86.CheckSigDeleteInput
import BtcLean.Impl.ISA.X86.CheckSigDeleteInsert

/-!
  # The scan loop of FindAndDelete on x86-64

  Each pass skips the copies of the pattern at the iterator, reads one
  opcode and keeps it. The loop ends when no opcode can be read.

  Checked claims:
  * At the end the new script and the unread rest form the reference
    result.
  * Without a match the new script is the read part of the old one.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (findAndDeleteFrom)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs sp back script pattern ptr pdata : Word}
  {mine news : List (Word × Nat)} {k cap pcap found q : Nat} {g q' : Nat → Word} {u : State}
  {post : State → Prop} {code pat out : List UInt8}

/-- The bytes kept so far, when the scan has read `q` bytes. -/
structure DeleteProgress (code pat out : List UInt8) (q found : Nat) : Prop where
  /-- The iterator is in the script. -/
  within : q ≤ code.length
  /-- The deletion of the rest completes the result. -/
  total : out ++ findAndDeleteFrom pat (code.drop q) = findAndDeleteFrom pat code
  /-- Without a match everything was kept. -/
  whole : found = 0 → out = code.take q
  /-- Each match has at least one byte. -/
  few : found ≤ q
  /-- Nothing is kept twice. -/
  short : out.length ≤ q

/-- The state at the end of the scan. -/
def Scanned (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs back script pattern ptr : Word)
    (code pat : List UInt8) (v : State) : Prop :=
  ∃ d c news steps cur out q found, CallSite sp fs v.regs (delete + 895) v ∧
    DeleteLive v.regs pattern (ptr + word code.length) found ∧
    (∀ b ∈ scriptBlocks d c, b ∈ news) ∧ GrowthLeft code.length c steps ∧
    DeleteMemory H S base start (scriptBlocks d c ++ mine) news (k + steps) g sp fs back script
      cur v.mem ∧ DeleteResult v.mem sp d c out ∧
    v.regs 3 = ptr + word q ∧ v.regs 5 = word (code.length - q) ∧
    v.regs 12 = word (code.length - q) ∧ q ≤ code.length ∧ out.length ≤ q ∧
    found ≤ code.length ∧ out ++ code.drop q = findAndDeleteFrom pat code ∧
    (found = 0 → out ++ code.drop q = code)

/-- The scan from any opcode boundary. -/
theorem deleteScan (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (source : DeleteInput H S base start mine sp script ptr cap code)
    (target : DeleteInput H S base start mine sp pattern pdata pcap pat) (some : 0 < pat.length)
    (limit : slack code.length ≤ heapLimit)
    (next : ∀ v, Scanned H S base start mine k g sp fs back script pattern ptr code pat v →
      Served p lib post v)
    (state : Appended H S base start mine k code.length g q' sp fs back script (ptr + word q) out u)
    (live : DeleteLive q' pattern (ptr + word code.length) found)
    (progress : DeleteProgress code pat out q found) : Served p lib post u := by
  have lim : heapLimit = 32768 := rfl
  have most : code.length ≤ 32768 := by unfold slack at limit; omega
  have room := frame.room ses (by decide)
  have shortp := target.object.short
  induction left : code.length - q using Nat.strongRecOn generalizing q q' u out found with
  | _ rem ih =>
  subst left
  obtain ⟨d, c, news, steps, site, same, known, grow, mem, result⟩ := state
  have source1 := source.now frame mem.trail
  have target1 := target.now frame mem.trail
  have linked1 := ses.code mem.work
  obtain ⟨within, total, whole, few, short⟩ := progress
  obtain ⟨pc, top, -, tls, df⟩ := site
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  have live1 : DeleteLive r pattern (ptr + word code.length) found :=
    ⟨(same 13 (by simp)).trans live.found, (same 14 (by simp)).trans live.pattern,
      (same 15 (by simp)).trans live.last⟩
  obtain ⟨-, t1, path1, pc1, tls1, seek1, mem1⟩ := seekEnter (f := f) (fs := fs0)
    (rem := code.length - q) linked1 room top live1 mem.iter
    (by rw [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within]) (by omega)
    (target.access ses) target1
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  subst pc1 tls1 mem1
  have field : pcap ≠ 0 → readLE m1 pattern 8 = pdata := by
    intro ne
    rcases target1.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none ne
    · exact block.ptr
  obtain ⟨-, t2, path2, j, pc2, tls2, keep2, fit2, seek2, iter2, drop2⟩ := deleteSkip (f := f1)
    (fs := fs1) linked1 room seek1 within (by omega) some shortp few mem.iter (target.access ses)
    field (target.contents ses frame) (source.contents ses frame) target.away.reads
    (target.place frame).2.reads (source.place frame).2.reads target1.bytes source1.bytes
  have mem2 := mem.move frame keep2 (by decide) (by decide) (by decide) iter2
  have object2 := mem.object result.script frame keep2 (by decide) (by decide)
  have spill2 := (keep2.read (StackBlock.clearSpot sp 8 4 (by decide))).trans result.spill
  -- the next opcode
  have linked2 := ses.code mem2.work
  obtain ⟨pc2', r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2
  have ref2 : readLE m2 (sp + 16#64) 8 = script := mem2.args (16, script) (by simp [deleteArgs])
  obtain ⟨-, t3, path3, call3, arg7, arg2, arg1, arg6, same3⟩ := deleteAsk (f := f2) (fs := fs2)
    linked2 room seek2.top ref2 (source.access ses) (source.now frame mem2.trail)
  have path13 : CheckedTrace p _ t3 := path1.trans (path2.trans path3)
  have link3 := call3.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have mem3 := mem2.stores frame link3 (by decide) (by decide) (by decide) (by decide)
  have object3 := mem2.object object2 frame link3 (by decide) (by decide)
  have spill3 := (link3.read (StackBlock.clearSpot sp 8 4 (by decide))).trans spill2
  have restLen : (code.drop (q + j * pat.length)).length = code.length - (q + j * pat.length) :=
    List.length_drop
  have part3 := source.part frame (q := q + j * pat.length)
    (n := code.length - (q + j * pat.length)) (by omega)
  rw [← restLen, List.take_length] at part3
  have src3 := part3.source ses mem3
  obtain ⟨t4, path4, site4, keep4, answer⟩ := readToken (ses.code mem3.work) call3
    (path13.direction.trans df) (by decide) room ses.tls (frame.guard ses) arg7 arg2 arg1
    (by rw [arg6, restLen, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' fit2]) mem3.iter
    src3.frame.reads src3.read (by omega) src3.bytes
  have mem4 := mem3.move frame keep4 (by decide) (by decide) (by decide) rfl
  have object4 := mem3.object object3 frame keep4 (by decide) (by decide)
  have spill4 := (keep4.read (StackBlock.clearSpot sp 8 4 (by decide))).trans spill3
  have live4 : DeleteLive t4.regs pattern (ptr + word code.length) (found + j) :=
    ⟨((site4.kept 13 (by simp [calleeSaved])).trans (same3 13 (by simp [calleeSaved]))).trans
        seek2.live.found,
      ((site4.kept 14 (by simp [calleeSaved])).trans (same3 14 (by simp [calleeSaved]))).trans
        seek2.live.pattern,
      ((site4.kept 15 (by simp [calleeSaved])).trans (same3 15 (by simp [calleeSaved]))).trans
        seek2.live.last⟩
  have cur4 := ((site4.kept 3 (by simp [calleeSaved])).trans
    (same3 3 (by simp [calleeSaved]))).trans seek2.cur
  have rest4 := ((site4.kept 5 (by simp [calleeSaved])).trans
    (same3 5 (by simp [calleeSaved]))).trans seek2.rest
  have wide4 := ((site4.kept 12 (by simp [calleeSaved])).trans
    (same3 12 (by simp [calleeSaved]))).trans seek2.wide
  have linked4 := ses.code mem4.work
  have step : j ≤ j * pat.length := Nat.le_mul_of_pos_right j some
  have path : CheckedTrace p _ t4 := path13.trans path4
  refine .code path ?_
  generalize at_ : q + j * pat.length = z at *
  have cursor4 := mem4.iter
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := t4
  obtain ⟨pc4', top4, -, tls4, df4⟩ := site4
  dsimp only at *
  subst pc4' tls4
  unfold Core.ReadResult at answer
  cases parse : Scan.read (code.drop z) with
  | none =>
    rw [parse] at answer
    obtain ⟨-, t5, path5, pc5, tls5, mem5, regs5⟩ := deleteLast (f := f4) (fs := fs4) linked4
      answer.1
    have rest := Spend.deleteFrom_none drop2 parse
    refine .code path5 (next t5 ⟨d, c, news, steps, _, out, z, found + j,
      ⟨pc5, by rw [regs5]; exact top4, fun _ _ => rfl, tls5, path5.direction.trans df4⟩,
      regs5 ▸ live4, known, grow, mem5 ▸ mem4, mem5 ▸ ⟨object4, spill4⟩, regs5 ▸ cur4,
      regs5 ▸ rest4, regs5 ▸ wide4, fit2, by omega, by omega, rest ▸ total, fun none => ?_⟩)
    obtain rfl : z = q := by
      have : j = 0 := by omega
      simpa [this] using at_.symm
    rw [whole (by omega), List.take_append_drop]
  | some token =>
    obtain ⟨token, rest⟩ := token
    rw [parse] at answer
    obtain ⟨yes, -, moved⟩ := answer
    obtain ⟨rfl, size, pos, kept⟩ := Spend.deleteFrom_some drop2 parse
    rw [List.length_drop] at size
    have shortOut := object4.short
    obtain ⟨-, t5, path5, pc5, tls5, mem5, size5, end5, same5⟩ := deleteFound (f := f4)
      (fs := fs4) (cap := c) linked4 room top4 yes moved spill4 shortOut (by
        rintro rfl
        rcases object4.form with ⟨le, -⟩ | ⟨bad, -⟩
        · exact le
        · omega)
    have keptPart := source.part frame (q := z) (n := token.byteSize) (by omega)
    have newLen : ((code.drop z).take token.byteSize).length = token.byteSize := by
      rw [List.length_take, List.length_drop]
      omega
    have cur5 : ptr + word z + word token.byteSize = ptr + word (z + token.byteSize) := by
      rw [BitVec.add_assoc, Counts.add]
    rw [moved, cur5] at mem4
    refine .code path5 (deleteInsert ses frame (mem5 ▸ mem4) known (mem5 ▸ ⟨object4, spill4⟩)
      grow (by rw [newLen]; omega) limit pc5 ⟨rfl, (same5 4 (by simp)).trans top4,
        fun _ _ => rfl, tls5, path5.direction.trans df4⟩ ((same5 3 (by simp)).trans cur4) size5
      (by rw [newLen, cur5]) (fun _ => end5.trans cur5) keptPart
      fun v state => ?_)
    refine ih (code.length - (z + token.byteSize)) (by omega) state
      ⟨(same5 13 (by simp)).trans live4.found, (same5 14 (by simp)).trans live4.pattern,
        (same5 15 (by simp)).trans live4.last⟩ ⟨by omega, ?_, fun none => ?_, by omega, ?_⟩ rfl
    · rw [← total, kept, List.append_assoc, List.drop_drop]
    · obtain rfl : z = q := by
        have : j = 0 := by omega
        simpa [this] using at_.symm
      rw [whole (by omega), List.take_add]
    · rw [List.length_append, newLen]
      omega

end BtcLean.Impl.ISA.X86.CheckSig
