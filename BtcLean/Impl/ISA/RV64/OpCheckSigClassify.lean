import BtcLean.Impl.ISA.RV64.ExecuteClassifyCall
import BtcLean.Impl.ISA.RV64.ExecuteVerifierRoute
import BtcLean.Impl.ISA.RV64.GoClassify
import BtcLean.Impl.ISA.RV64.GoTarget
import BtcLean.Impl.ISA.RV64.OpCheckSigClassified
import BtcLean.Impl.ISA.RV64.OpCheckSigJudged

/-!
  # The RV64 CHECKSIG opcode tests the constructor's error

  The opcode saves the error in its frame, allocates an empty script error and
  calls errors.As.

  Checked claims:
  * The two calls spare the frame above the argument slots and everything
    outside the stack area.
  * Every run from the failed constructor reaches the end of errors.As with
    the error in the frame and with the answer in a register.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Issue Fresh)
open BtcLean.Impl.ISA.Spend (Parsed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8} {m : Memory}
  {answer : Parsed} {spent : Nat} {tag : Word}
  {s t u v w : State}

/-- The stack area of errors.As lies in the area of the opcode. -/
theorem classifyArea_eq (E : Service) (a : StackArea) :
    classifyArea E a.sp = a.callee 0 E.depth 40 := by
  unfold classifyArea StackArea.callee
  rw [show a.sp - word 0 = a.sp from BitVec.sub_zero _]

/-- The allocation and errors.As together keep every safe byte outside their
argument slots. -/
theorem spared (made : TargetReply p H t u) (same : v.mem = u.mem)
    (reply : ClassifyReply H E (t.regs 2) c.thread (btcdRV64OpcodeCheckSigBase + 2016)
      tag (u.regs 10) v.mem w) {x : Word} (safe : H.Safe (t.regs 2) t.mem x)
    (away : 40 ≤ (x - t.regs 2).toNat ∨ (x - t.regs 2).toNat < 8) :
    w.mem x = t.mem x := by
  have shift : (x - (t.regs 2 + 8)).toNat = (x - t.regs 2 - 8).toNat := by rw [BitVec.sub_sub]
  have outside : 32 ≤ (x - (t.regs 2 + 8)).toNat := by
    rw [shift, BitVec.toNat_sub]
    have := (x - t.regs 2).isLt
    simp only [BitVec.reduceToNat]
    omega
  have fresh : 24 ≤ (x - u.regs 10).toNat := by
    have apart := GoHeap.free_apart (H := H) (n := 24) made.fresh (b := x) (k := 1)
      ⟨by have := x.isLt; omega, fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
        exact safe.live⟩ 0 (by decide)
    rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _] at apart
  have first := made.kept x safe (by omega)
  refine (reply.kept x ?_ outside fresh).trans ((congrFun same x).trans first)
  rw [same]
  exact safe.grown made.grown

/-- From the failed constructor to the end of errors.As. -/
theorem Judged.classify
    (judged : Judged p H S V E a c flags script sig key method answer spent m s)
    (frame : Frame p H S V E a c script sig key) (used : a.Used H m) (bad : answer ≠ .ready)
    (room : H.charge 24 + E.fee ≤ H.room s.mem) (make : MakesTarget p lib H)
    (classifies : Classifies p lib H E) :
    Served p lib (Classified p H S V E a c flags script sig key answer (s.regs 13) (s.regs 14)
      (spent + (H.charge 24 + E.fee)) m) s := by
  have held := frame.place.held
  have deep := frame.deep
  have top := frame.top
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have jump : (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline) ∈ texts :=
    .tail _ (.tail _ (.head _))
  have object : (btcdRV64NewObjectBase, btcdRV64NewObject) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have hop : (btcdRV64ErrorsAsTrampolineBase, btcdRV64ErrorsAsTrampoline) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have test : (btcdRV64ErrorsAsBase, btcdRV64ErrorsAs) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have ex := frame.code _ opcode
  have base {P : Word → Prop} (area : Span P (a.sp - word a.depth) (a.depth + a.top)) :
      Span P a.sp 736 := by
    simpa [word] using held.high (off := 0) (n := 736) area (by omega)
  have away {t : Word × Array (BitVec 8)} (mem : t ∈ texts) :
      DisjointRead a.sp 736 t.1 t.2.size := by
    simpa [word] using held.apart (off := 0) (n := 736) (frame.text mem) (by omega)
  have code := judged.paused.env.code
  have start := allocateIssue (r := s.regs) (code _ opcode).2 ex (away opcode) (code _ jump).2
    (frame.code _ jump) (away jump) (base held.write) lined.1 judged.stack
  rw [show btcdRV64OpcodeCheckSigBase + 1978 = s.pc from (judged.failed bad).symm] at start
  refine Served.block start fun t ⟨tpc, t1, t2, t27, t10, tmem⟩ => ?_
  let half := storeLE 8 s.mem (a.sp + 384) (s.regs 13)
  have one : Framed s.mem half (a.sp + word 384) 8 := fun _ _ gap => gap.read_store _ _
  have two : Framed half t.mem (a.sp + word 728) 8 := fun _ _ gap => by
    rw [tmem]
    exact gap.read_store _ _
  have paused := (judged.paused.write frame one (by decide) (by decide)).write frame two
    (by decide) (by decide)
  have issue := (judged.issue.after held used (SigParse.framed_step held one (by omega))).after
    held used (SigParse.framed_step held two (by omega))
  have words : readLE t.mem (a.sp + 384) 8 = s.regs 13 ∧
      readLE t.mem (a.sp + 728) 8 = s.regs 14 := by
    rw [tmem]
    exact savedIssue_words _ _ _ _
  have thread : t.regs 27 = c.thread := t27.trans judged.thread
  have space : H.charge 24 + E.fee ≤ H.room t.mem := by
    have first := (SigParse.framed_step held one (by omega)).grown.room
    have second := (SigParse.framed_step held two (by omega)).grown.room
    omega
  have data := paused.env.data _ (.head _)
  refine make.enter ⟨tpc, (paused.env.code _ object).2, by rw [t1]; decide, ⟨t10, data.2⟩,
    data.1.mono fun _ h => h.read⟩ (by omega) fun u upc made => ?_
  have small : a.sp.toNat + a.top ≤ 2 ^ 64 := (held.base held.write).1
  have inside (off : Nat) (h : off < 1104) : (a.sp + word off - a.sp).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  have early (off : Nat) (h : off < 1104) (apart : off < 8 ∨ 16 ≤ off) :
      u.mem (a.sp + word off) = t.mem (a.sp + word off) := by
    refine made.kept _ (by rw [t2]; exact paused.env.used.area.2 off (by omega)) ?_
    rw [t2, ← BitVec.sub_sub, BitVec.toNat_sub, inside off h]
    simp only [BitVec.reduceToNat]
    omega
  have quiet : Quiet a.sp t.mem u.mem := fun off mem i hi => by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
    exact early _ (by omega) (by omega)
  have step : a.Step H (H.charge 24) t.mem u.mem := ⟨made.grown, fun x safe off =>
    made.kept x (by rw [t2]; exact safe) (by
      have far := held.off_high (off := 8) (n := 8) off (by omega)
      rw [t2]
      exact far)⟩
  have upaused := paused.after frame step quiet
  have uissue := issue.after held used step
  have uword (off : Nat) (low : 16 ≤ off) (high : off + 8 ≤ 1104) :
      readLE u.mem (a.sp + word off) 8 = readLE t.mem (a.sp + word off) 8 := by
    have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := 8)
      (off := 0) (n := 8) (m := t.mem) (heap := u.mem) (fun i hi => by
        rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact early _ (by omega) (by omega)) (by decide)
    simpa [word] using eq
  have next := callErrorsAs (r := u.regs) (upaused.env.code _ opcode).2 ex
    (upaused.env.code _ hop).2 (frame.code _ hop) (base held.read) lined.1 (made.stack.trans t2)
  rw [show btcdRV64OpcodeCheckSigBase + 1996 = u.pc from (upc.trans t1).symm] at next
  refine Served.block next fun v ⟨vpc, v1, v2, v27, v10, v11, v12, v13, vmem⟩ => ?_
  have area := classifyArea_eq E a
  have inner {x : Word} (h : a.Input p H u.mem x) :
      (classifyArea E a.sp).Input p H v.mem x := by
    rw [area, vmem]
    exact h.callee held (by omega) (by omega)
  have call : ClassifyCall p H E a.sp c.thread (btcdRV64OpcodeCheckSigBase + 2016)
      (s.regs 13) (s.regs 14) (u.regs 10) v := {
    pc := vpc
    loaded := by rw [vmem]; exact (upaused.env.code _ test).2
    link := v1
    even := by decide
    stack := v2
    goroutine := v27.trans (made.thread.trans thread)
    source := ⟨v10.trans ((uword 384 (by decide) (by decide)).trans words.1),
      v11.trans ((uword 728 (by decide) (by decide)).trans words.2)⟩
    pointer := ⟨v12, v13⟩
    known := by
      cases kind : answer with
      | encoding failure =>
        rw [kind] at uissue
        exact .inl ⟨uissue.1, uissue.2.1, uissue.2.2.1.mono fun _ h => inner (h.input held used)⟩
      | malformed =>
        rw [kind] at uissue
        exact .inr uissue
      | ready => exact absurd kind bad
    held := by rw [area]; exact held.callee (by omega) (by omega)
    used := by rw [area, vmem]; exact upaused.env.used.callee held (by omega) (by omega)
    guard := upaused.env.guard.mono fun _ h => inner h
    bound := by
      have bound := upaused.env.bound
      rw [vmem]
      omega
    buffer := ⟨⟨made.access.1.1, fun i hi => inner (Fresh.input ⟨made.access.1.2 i hi,
      made.fresh i hi, made.live i hi⟩ held paused.env.used)⟩, made.access.2⟩
    type := by
      have type := upaused.env.types _ (.head _)
      exact ⟨type.1.mono fun _ h => inner h, by rw [vmem]; exact type.2⟩
    image := fun x mem => ⟨inner (upaused.env.images.2 x mem).1, by
      rw [vmem]
      exact (upaused.env.images.2 x mem).2⟩
    room := by
      have grown := made.grown.room
      rw [vmem]
      omega }
  refine (classifies _ _ _ _ _ _ _ call).bind fun w reply => .done ?_
  rw [← t2] at reply
  have keep {x : Word} (safe : H.Safe a.sp t.mem x)
      (apart : 40 ≤ (x - a.sp).toNat ∨ (x - a.sp).toNat < 8) : w.mem x = t.mem x :=
    spared made vmem reply (by rw [t2]; exact safe) (by rw [t2]; exact apart)
  have both : a.Step H (H.charge 24 + E.fee) t.mem w.mem :=
    ⟨made.grown.trans (by rw [← vmem]; exact reply.grown), fun x safe off =>
      keep safe (.inl (held.off_base off (by omega)))⟩
  have last (off : Nat) (h : off < 1104) (apart : off < 8 ∨ 40 ≤ off) :
      w.mem (a.sp + word off) = t.mem (a.sp + word off) :=
    keep (paused.env.used.area.2 off (by omega)) (by rw [inside off h]; omega)
  have hold : Quiet a.sp t.mem w.mem := fun off mem i hi => by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
    exact last _ (by omega) (by omega)
  have wword (off : Nat) (low : 40 ≤ off) (high : off + 8 ≤ 1104) :
      readLE w.mem (a.sp + word off) 8 = readLE t.mem (a.sp + word off) 8 := by
    have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := 8)
      (off := 0) (n := 8) (m := t.mem) (heap := w.mem) (fun i hi => by
        rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact last _ (by omega) (by omega)) (by decide)
    simpa [word] using eq
  exact {
    pc := reply.pc
    stack := reply.stack.trans t2
    thread := reply.thread
    bit := reply.bit
    words := ⟨(wword 384 (by decide) (by decide)).trans words.1,
      (wword 728 (by decide) (by decide)).trans words.2⟩
    issue := issue.after held used both
    paused := paused.after frame both hold }

end BtcLean.Impl.ISA.RV64.OpCheckSig
