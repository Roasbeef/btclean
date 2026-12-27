import BtcLean.Impl.ISA.TapscriptCheck
import BtcLean.Impl.ISA.TapscriptTaken
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.TapscriptBuildRun
import BtcLean.Impl.ISA.X86.TapscriptDispatch

/-!
  # The two calls of a tapscript signature check in btcd on x86-64

  Both OP_CHECKSIG and OP_CHECKSIGADD call the constructor of the tapscript
  verifier, copy its result inside their frame, and call the verify method on the
  copy. The two opcodes have different frames. This module states the calls for
  any frame that is large enough.

  Checked claims:
  * The constructor leaves its result at the start of the frame.
  * The verify method answers true exactly if the key is of an unknown type or the
    Schnorr check of Script accepts the signature, also with a signature cache whose
    contract the caller gives.
  * The callees keep the known words of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The code and the services of both calls. -/
structure CallTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The constructor of the Taproot verifier and the services. -/
  build : BuildTools p lib H depth I start e fee most
  /-- The two callees and the tapscript verifier. -/
  texts : ∀ t ∈ [makerText, dispatchText, scriptText, annexed true,
    (btcdAMD64ScriptPathWithVersionBase, btcdAMD64ScriptPathWithVersion)], Linked p I start t

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b vm x link : Word}
  {depth depth' cost e fee most top c off size : Nat} {I J : Word → Prop}
  {start first m m0 : Memory} {s : State} {A : StackArea} {sig key : List UInt8}
  {area copies : List (Nat × Nat)} {ctx : SpendContext}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {l : Fields} {sc : Word}

namespace CallTools

/-- The tools of the constructor. -/
theorem maker (h : CallTools p lib H depth I start e fee most) :
    MakerTools p lib H depth I start e fee most := ⟨h.build, h.texts _ (.head _)⟩

/-- The tools of the verify method. -/
theorem method (h : CallTools p lib H depth I start e fee most) :
    DispatchTools p lib H depth I start e fee most :=
  ⟨⟨h.build.verify, fun t mem => h.texts t (.tail _ (.tail _ mem))⟩, h.texts _ (.tail _ (.head _))⟩

/-- The tools also work with more inputs. -/
theorem widen (h : CallTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    CallTools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  ⟨h.build.widen f, fun t mem => (h.texts t mem).widen f⟩

/-- The tools stay valid while the inputs do. -/
theorem now (h : CallTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    CallTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

end CallTools

/-- The heap that one signature check takes at most. -/
def checkCost (H : GoHeap) (fee : Nat) (ext : ScriptPathExtension) (annex : Option (List UInt8)) :
    Nat := buildCost H fee + scriptCost H fee ext annex + H.charge 24

/-- What the opcode with the signature `sig` takes from the heap. An empty signature can only give
an error. -/
def signCost (H : GoHeap) (fee : Nat) (ext : ScriptPathExtension) (annex : Option (List UInt8))
    (sig : List UInt8) : Nat := if sig = [] then H.charge 24 else checkCost H fee ext annex

/-- An error costs no more than this. -/
theorem error_signCost : 0 + H.charge 24 ≤ signCost H fee ext annex sig := by
  unfold signCost checkCost
  split <;> omega

/-- An opcode converts an error that it built and returns it. -/
theorem failCall (tools : CallTools p lib H depth' I start e fee most)
    (h : Raises top area p H sp g depth I start first l cost off b s)
    (place : 16 ≤ off ∧ off + 24 ≤ top) (avoid : Avoid l [(0, 16)] top)
    (within : Within [(0, 16)] area)
    (leave : ∀ t, ReadyIn top area p H sp g depth I start first (Runs b sp g) l
      (cost + H.charge 24) t → CheckedArrives p t fun u => Fails size sp g link u ∧ u.mem = t.mem)
    (deep : 8 + e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Fails size sp g link u ∧
      GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l (cost + H.charge 24)
        u.mem) s := by
  obtain ⟨ready, tag, at_⟩ := h
  exact ready.convert (tools.build.parse.texts _ (by simp)) tools.build.parse.type
    tools.build.parse.errors deep tag at_ place.1 place.2 avoid within room fun t ht =>
      Served.block (leave t ht) fun u ⟨failed, um⟩ => .done ⟨failed, by
        rw [um]
        exact ht.locals⟩

/-- A callee returned and changed only the first `n` bytes of the frame. -/
theorem ReadyIn.answered {c : State → Prop} {n more : Nat} {t : State}
    (h : ReadyIn top area p H sp g depth I start first c l cost s) (run : Runs a sp g t)
    (effect : GoEffect p writerAssert H sp [(sp, n)] more s.mem t.mem)
    (avoid : Avoid l [(0, n)] top) (within : Within [(0, n)] area) (inner : n ≤ top) :
    ReadyIn top area p H sp g depth I start first (Runs a sp g) l (cost + more) t :=
  ⟨run, h.locals.step (os := []) (rs := [(0, n)])
    (by
      rw [List.nil_append, show GoLocals.parts ⟨sp, depth, top⟩ [(0, n)] = [(sp, n)] from
        congrArg (fun a => [(a, n)]) (BitVec.add_zero sp)]
      exact effect) (fun _ no => by cases no) avoid within (by simpa using inner)⟩

/-- The constructor returns to the opcode with its result in the frame. -/
theorem buildCall (tools : CallTools p lib H (depth - 496) I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first (Calls maker a sp g) l cost s)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start (s.regs 0) (s.regs 3) (s.regs 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start (s.regs 7) (s.regs 6) (s.regs 8) sig)
    (at_ : s.regs 9 = vm) (full : key.length = 32 → s.regs 0 ≠ 0)
    (check : TapscriptCheck p I start vm x ctx annex ext key sig most sc)
    (avoid : Avoid l [(0, 344)] top) (within : Within [(0, 344)] area) (tall : 344 ≤ top)
    (deep : e + 328 ≤ depth) (room : cost + buildCost H fee ≤ H.room first) :
    Served p lib (fun t =>
      ReadyIn top area p H sp g depth I start first (Runs a sp g) l (cost + buildCost H fee) t ∧
      Taken p H ⟨sp, depth, top⟩ I start (sp + word 0) vm key sig annex ext (t.regs 0)
        t.mem sc) s := by
  have f := h.locals.frame
  have same : ∀ y, (p.readable y ∧ I y) → s.mem y = start y := fun y h => f.same y h.2
  refine (makerRun (S := sp) (D := depth) (key := key) (sig := sig) (annex := annex) (ext := ext)
    (sc := sc)
    (tools.now f).maker (keys.kept same fun _ => id) (sigs.kept same fun _ => id)
    (by rw [at_]; exact check.engine.kept same) check.short full h.run
    (f.enter (d := depth) (top := 344) (Nat.le_refl _) tall).rebase h.locals.cached deep
    (by have := h.locals.effect.grown.room; omega)).mono fun t ⟨back, made, effect⟩ => ?_
  rw [at_] at made
  refine ⟨h.answered back effect avoid within tall, ?_⟩
  rw [show sp + word 0 = sp from BitVec.add_zero sp]
  exact made.taken f (check.engine.args same)

/-- The verify method answers the opcode, which copied the result of the
constructor from `m0` to the offset `c` of its frame, with the signature cache at
`sc`. -/
theorem verifyCallWith (tools : CallTools p lib H (depth - 496) I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first (Calls dispatch a sp g) l cost s)
    (at_ : s.regs 0 = sp + word c)
    (taken : Taken p H ⟨sp, depth, top⟩ I start (sp + word 0) vm key sig annex ext 0 m0 sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (before : GoFrame p H ⟨sp, depth, top⟩ g I start m0)
    (moves : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, top⟩ copies) 0 m0 s.mem)
    (words : ∀ i < 36, readLE s.mem (sp + word (c + 8 * i)) 8 = readLE m0 (sp + word (0 + 8 * i)) 8)
    (inner : ∀ r ∈ copies, r.1 + r.2 ≤ top) (fits : 8 ≤ c ∧ c + 288 ≤ top) (line : c % 8 = 0)
    (check : TapscriptCheck p I start vm x ctx annex ext key sig most sc)
    (avoid : Avoid l [(0, 8)] top) (within : Within [(0, 8)] area)
    (deep : 16 ≤ e ∧ e + 600 ≤ depth) (room : cost + scriptCost H fee ext annex ≤ H.room first) :
    Served p lib (fun t =>
      ReadyIn top area p H sp g depth I start first (Runs a sp g) l
        (cost + scriptCost H fee ext annex) t ∧
      t.regs 0 &&& 0xff =
        if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then 0 else 1) s := by
  have f := h.locals.frame
  by_cases size : key.length = 32
  · cases result : parsed key sig with
    | none => exact absurd ⟨size, result⟩ (taken.fine.mp rfl)
    | some found =>
      obtain ⟨kind, body⟩ := found
      obtain ⟨o, lent, tag, leaf, copy⟩ :=
        taken.lend (low := 8) size result before f moves inner fits line words
      have given := check.given kind body result
      refine (dispatchRun (I := Among I [(sp + word c, 288), (o, 160)]) (D := depth) (e := e)
        (fee := fee) (most := most) (i := ctx.index) (outs := ctx.spentOutputs) (tx := ctx.tx)
        (hashKind := kind) (key := key) (sig := body) (annex := annex) (ext := ext)
        (v := engineArgs start vm kind) (tools.widen f).method
        (by
          rw [at_]
          exact ⟨by have := leaf.1.1; omega, fun i hi => leaf.1.2 i (by omega)⟩)
        (by rw [at_]; exact tag) (by rw [at_]; exact leaf) (by rw [at_]; exact copy)
        (cache.now (fun _ => .inl) f.same)
        (given.kept f.same fun _ => .inl)
        (check.body.trans (given.tx.body fun a mem => f.same a mem.2).symm) check.long
        ⟨check.short.1, by
          obtain ⟨rfl, -⟩ := parsed_body result
          rw [List.length_take]
          have := check.short.2
          omega⟩ h.run lent h.locals.cached deep
        (by have := h.locals.effect.grown.room; omega)).mono fun t ⟨back, bit, effect⟩ =>
          ⟨h.answered back effect avoid within (by omega), bit.trans ?_⟩
      have same : accepts ctx annex key sig (some ext) =
          verdict ctx.spentOutputs ctx.tx ctx.index kind annex key body (some ext) := by
        unfold accepts
        rw [result]
      rw [same]
      cases verdict ctx.spentOutputs ctx.tx ctx.index kind annex key body (some ext) <;>
        simp [size]
  obtain ⟨lent, tag⟩ := taken.lendUnknown (low := 8) size f fits words
  have span := lentSpan (os := [(sp + word c, 288)]) (I := I) f fits.2 (.head _)
  exact (unknownRun (I := Among I [(sp + word c, 288)]) (D := depth) tools.build.parse.user
    (tools.widen f).method.text
    (by
      rw [at_]
      exact ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩)
    (by rw [at_]; exact tag) h.run lent h.locals.cached (by omega)).mono
    fun t ⟨back, bit, effect⟩ =>
      ⟨(h.answered back effect avoid within (by omega)).weaken (by omega),
        bit.trans (ite_eq_right fun no => size no.1).symm⟩

/-- The verify method answers the opcode, which copied the result of the
constructor from `m0` to the offset `c` of its frame. -/
theorem verifyCall (tools : CallTools p lib H (depth - 496) I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first (Calls dispatch a sp g) l cost s)
    (at_ : s.regs 0 = sp + word c)
    (taken : Taken p H ⟨sp, depth, top⟩ I start (sp + word 0) vm key sig annex ext 0 m0)
    (before : GoFrame p H ⟨sp, depth, top⟩ g I start m0)
    (moves : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, top⟩ copies) 0 m0 s.mem)
    (words : ∀ i < 36, readLE s.mem (sp + word (c + 8 * i)) 8 = readLE m0 (sp + word (0 + 8 * i)) 8)
    (inner : ∀ r ∈ copies, r.1 + r.2 ≤ top) (fits : 8 ≤ c ∧ c + 288 ≤ top) (line : c % 8 = 0)
    (check : TapscriptCheck p I start vm x ctx annex ext key sig most)
    (avoid : Avoid l [(0, 8)] top) (within : Within [(0, 8)] area)
    (deep : 16 ≤ e ∧ e + 600 ≤ depth) (room : cost + scriptCost H fee ext annex ≤ H.room first) :
    Served p lib (fun t =>
      ReadyIn top area p H sp g depth I start first (Runs a sp g) l
        (cost + scriptCost H fee ext annex) t ∧
      t.regs 0 &&& 0xff =
        if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then 0 else 1) s :=
  verifyCallWith tools h at_ taken (SigCache.TapCache.none tools.build.verify.schnorr rfl) before
    moves words inner fits line check avoid within deep room

end BtcLean.Impl.ISA.X86.Taproot
