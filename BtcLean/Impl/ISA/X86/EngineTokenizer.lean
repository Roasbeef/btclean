import BtcLean.Impl.ISA.X86.EngineSelect
import BtcLean.Impl.ISA.RV64.EngineTokenizer

/-!
  # The embedded x86-64 tokenizer

  The vector stores clear the same bytes as the RV64 word stores.
  Both machines install the same header and initial ordinal.

  Checked claims:
  * The fresh tokenizer points to the selected script.
  * The transaction copy starts with the engine, script headers,
    stacks and caller state preserved.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (tokenizer tokenizer_framed tokenizer_fresh roots withObject)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt : Word} {s : State}

/-- The model selects the locking script when the caller's unlocking
script is empty. -/
def tokenModel (vm pair script len cap : Word) (r : Nat → Word) (main alt : Word) : Memory :=
  tokenizer (stacksModel vm pair len r main alt) vm (if len = 0 then r 0 else script)
    (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap)

/-- The byte model contains a fresh tokenizer for the chosen script. -/
theorem tokenModel_fresh (vm pair script len cap : Word) (r : Nat → Word) (main alt : Word) :
    Fresh (tokenModel vm pair script len cap r main alt) (vm + 176)
      (if len = 0 then r 0 else script) (if len = 0 then r 3 else len)
      (if len = 0 then r 1 else cap) :=
  tokenizer_fresh ..

/-- The current engine model and both stack allocations survive to transaction copy. -/
def AtCopyWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NewEngineBase + 2005 ∧ s.regs 4 = sp + 8 ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 3 = vm ∧ s.regs 2 = vm + 8 ∧
  Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The constructor has the transaction destination and both stacks
and the embedded tokenizer are initialized. -/
def AtCopy (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  AtCopyWith (tokenModel vm pair script len cap r main alt)
    p live sp fs vm pair m r script len cap main alt s

/-- Given the starting script index, the checked tokenizer stores
update the supplied model before the transaction copy. -/
theorem AtTokenizerWith.initialize {model : Memory}
    (h : AtTokenizerWith model p live sp fs vm pair m r script len cap main alt s)
    (index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0))
    (env : Setup p live sp m) :
    CheckedArrives p s (AtCopyWith
      (tokenizer model vm (if len = 0 then r 0 else script)
        (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap))
      p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨initial, ⟨pc, rs, fl, heap, tls⟩, trace, addr, top, bp, g, seg, lo, hi, ptr, token, data,
    size, capacity, mem⟩ := h.select index env
  dsimp only at addr top bp g seg lo hi ptr token data size capacity mem
  subst pc heap tls
  obtain ⟨_, _, _, _, _, _, _, _, first, second, frame⟩ := h
  have ready := env.after frame.kept
  have image := ready.engine
  have engine := frame.engine
  have safe := engine.apart image.2.2.1
  have write : UserSpan p.writable vm 440 := engine.2.1
  obtain ⟨_, ⟨pc, regs, flags, out, tls⟩, zero, dest, same, segment, clear⟩ :=
    clearTokenizer (f := fl) (fs := fs) image.1 image.2.1 (safe.storeField 176 88 (by decide))
      (write.field 176 88 (by decide)) token lo hi
  dsimp only at dest same segment clear
  subst pc regs out tls
  have stores : Framed s.mem (storeLE 88 s.mem (vm + 176) 0) vm 440 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have loaded := env.after (engine.preserved frame.kept stores)
  obtain ⟨_, t, tail, finish, pos, base, thread, segment, l, u, reg, dst, mem⟩ :=
    fillTokenizer (f := flags) (fs := fs) loaded.engine.1 image.2.1 safe
      (engine.apart env.protectedFlag) env.flag loaded.disabled write ptr
  refine ⟨initial, t, trace.trans (zero.trans tail), finish, pos.trans top,
    base.trans bp, thread.trans g, segment, l.trans lo, u.trans hi, reg, dst, first, second, ?_⟩
  rw [mem, data, size, capacity]
  exact frame.written (tokenizer_framed _ _ _ _ _) (frame.bytes.token _ _ _)

/-- From the script index test the constructor installs the selected
tokenizer and reaches the transaction copy with the saved state intact. -/
theorem AtTokenizer.initialize
    (h : AtTokenizer p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) :
    CheckedArrives p s (AtCopy p live sp fs vm pair m r script len cap main alt) :=
  AtTokenizerWith.initialize h h.headers.2.1 env

end BtcLean.Impl.ISA.X86.NewEngine
