import BtcLean.Impl.ISA.X86.ExecuteDropRuntime

/-!
  # Returning to x86-64 Step with the alternate stack error

  The stack already reserved for the constructor and tokenizer
  suffices for DropN. The original protected bytes determine the
  linked images and the goroutine's stack guard.

  Checked claims:
  * The index and link writes preserve protected reads outside
    the old constructor frame.
  * The DropN return proof works at any advanced opcode index.
  * For a single OP_0 the first conversion reached from Execute
    boxes error 28 and the linked method returns to Step.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t start : State} {f : Flags}
  {respond : State → Option State} {pk : List UInt8}

/-- The opcode index and link stores preserve live ranges outside
the original constructor frame, given separation from the engine. -/
theorem beforeDrop_kept (kept : Preserved live old 296 m heap)
    (free : StackClear live old)
    (engine : ∀ a n, Span live a n → DisjointRead vm 440 a n) :
    Preserved live old 296 m (beforeDrop heap (child old) vm) := by
  intro a n alive outside
  have slot := (separate (free a n alive outside)).storeField 120 8 (by decide)
  have index := (engine a n alive).storeField 160 8 (by decide)
  exact (slot.read_store _ _).trans ((index.read_store _ _).trans (kept a n alive outside))

/-- From the reached count-zero call the checked instructions
construct an error, invoke the helper once and retire the return
to the Step address pushed by the caller. -/
theorem DropAt.run {next : Word} (req : DropAt heap (child old) fs vm (r 14) next t)
    (path : CheckedTrace p start t)
    (kept : Preserved live old 296 m (beforeDropAt heap (child old) vm next))
    (env : Setup p live old m) (images : DropImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (free : StackClear live old)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (child old + 112) 16)
    (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u ∧
      Dropped protect (beforeDropAt heap (child old) vm next) (child old) fs (r 14) u := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, bp, thread, seg, lo, hi, _, count, mem⟩ := req
  dsimp only at addr top bp thread seg lo hi count mem
  subst pc out tls
  have layout := ctx.access.layout
  have method := images.method.after kept
  have box := images.convert.after kept
  have table := images.table.after kept
  have safe (a : Word) (n : Nat) (alive : Span live a n) (outside : DisjointRead old 296 a n) :
      DisjointRead (child old) 440 a n := separate (free a n alive outside)
  have write := region layout.write env.write
  obtain ⟨_, call, trace, request⟩ :=
    requestDrop (r := rs) (f := flags) (fs := fs) method.1 method.2.1
      (safe _ _ method.2.2.1 method.2.2.2) write top (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart]; exact enough write ctx.room (by decide))
      lo hi count
  rw [bp, thread] at request
  have ⟨_, _, _, _, _, _, _, _, frame, _⟩ := request
  have load {a : Word} {code : Array (BitVec 8)}
      (image : Mapped a code (beforeDropAt heap (child old) vm next))
      (alive : Span live a code.size) (outside : DisjointRead old 296 a code.size) :
      Mapped a code call.mem := by
    have slice := (safe a code.size alive outside).storeField 0 120 (by decide)
    exact frame.mapped (by simpa using slice) image
  exact request.finish (path.trans trace) runtime
    (load method.1 method.2.2.1 method.2.2.2) method.2.1 (method.2.2.1.mono liveCode)
    (load box.1 box.2.2.1 box.2.2.2) box.2.1
    (load table.1 table.2.2.1 table.2.2.2) (table.2.2.1.mono liveCode)
    (region layout.read env.read) link (Scan.read_eight _ _ _)

/-- The first completed opcode reaches the same checked DropN return
with the opcode index set to one. -/
theorem DropCall.run (req : DropCall heap (child old) fs vm (r 14) t)
    (path : CheckedTrace p start t)
    (kept : Preserved live old 296 m (beforeDrop heap (child old) vm))
    (env : Setup p live old m) (images : DropImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (free : StackClear live old)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (child old + 112) 16)
    (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u ∧
      Dropped protect (beforeDrop heap (child old) vm) (child old) fs (r 14) u := by
  exact DropAt.run (next := 1) (r := r) req path kept env images ctx free liveCode link runtime

/-- With a single OP_0 the first conversion from the public Execute
call copies error 28. The continuation still holds that error when
Step resumes. -/
theorem zeroDropped (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (child old + 112) 16)
    (size : r 3 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) u ∧
      Dropped protect (beforeDrop (afterZero s.mem (child old) vm main (r 5) ra) (child old) vm)
        (child old) fs (r 14) u := by
  obtain ⟨_, t, run, req⟩ := dropAfterZero ret env images ctx code stack free apart item size ra
  obtain ⟨_, _, _, _, success⟩ := ret
  have kept := beforeDrop_kept (afterZero_kept success free ra) free
    (fun _ _ alive => (returnedFrame success).engine.apart alive)
  exact req.run run kept env drop ctx free liveCode link runtime

end BtcLean.Impl.ISA.X86.Execute
