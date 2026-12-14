import BtcLean.Impl.ISA.RV64.EngineSelect

/-!
  # The in-engine RV64 tokenizer

  The selected input slice is installed at offset 176. The tokenizer
  starts at byte zero with opcode ordinal minus one and a nil error.
  The resulting frame is the input to the transaction copy.

  Checked claims:
  * The initialized fields satisfy the same fresh-tokenizer condition
    as the scanner.
  * The checked path from the index test reaches the transaction copy
    with the caller's live state and both script headers preserved.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt : Word} {s : State}

/-- The eleven zero stores followed by the four field stores. -/
def tokenizer (m : Memory) (vm data len cap : Word) : Memory :=
  tokenFields (storeLE 88 m (vm + 176) 0) vm data len cap

/-- Writes to the embedded tokenizer leave all reads outside the engine
unchanged. -/
theorem tokenizer_framed (m : Memory) (vm data len cap : Word) :
    Framed m (tokenizer m vm data len cap) vm 440 := by
  unfold tokenizer tokenFields
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The tokenizer stores have the same effect on the machine and model. -/
theorem EngineBytes.token (h : EngineBytes vm model heap) (data len cap : Word) :
    EngineBytes vm (tokenizer model vm data len cap) (tokenizer heap vm data len cap) :=
  ((((h.store _ _ _).store _ _ _).store _ _ _).store _ _ _).store _ _ _

private theorem zeroField (m : Memory) (vm off : Word) (n : Nat)
    (inside : ∀ j : Fin n, (off + BitVec.ofNat 64 j.val - 176).toNat < 88) :
    readLE (storeLE 88 m (vm + 176) 0) (vm + off) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have addr : vm + off + BitVec.ofNat 64 n - (vm + 176) = off + BitVec.ofNat 64 n - 176 := by
      rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm vm, BitVec.add_sub_cancel]
    rw [readLE, ih (fun j => inside ⟨j.val, by omega⟩)]
    simp only [storeLE, addr, ite_eq_left (inside ⟨n, by omega⟩)]
    simp

/-- The initialized tokenizer represents the selected script at offset
zero with ordinal minus one and both words of its error interface nil. -/
theorem tokenizer_fresh (m : Memory) (vm data len cap : Word) :
    Fresh (tokenizer m vm data len cap) (vm + 176) data len cap := by
  simp (disch := decide) only [Fresh, tokenizer, tokenFields, BitVec.add_assoc,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight,
    readLE_store32]
  exact ⟨trivial, trivial, trivial, zeroField _ _ _ _ (by decide), by decide,
    zeroField _ _ _ _ (by decide), zeroField _ _ _ _ (by decide)⟩

/-- The model selects the locking script when the caller's unlocking
script is empty. -/
def tokenModel (vm pair script len cap : Word) (r : Nat → Word) (main alt : Word) : Memory :=
  tokenizer (stacksModel vm pair len r main alt) vm (if len = 0 then r 10 else script)
    (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)

/-- The tokenizer is installed and the transaction destination is ready. -/
def AtCopyWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewEngineBase + 1476 ∧ s.regs 2 = sp ∧ s.regs 27 = r 27 ∧
  s.regs 11 = vm + 8 ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The constructor points to the transaction destination with both
stacks and the embedded tokenizer initialized. -/
def AtCopy (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  AtCopyWith (tokenModel vm pair script len cap r main alt)
    p live sp vm pair m r script len cap main alt s

/-- The selected header initializes the tokenizer while retaining the rest
of the engine model. -/
theorem AtTokenizerWith.initialize {model : Memory}
    (h : AtTokenizerWith model p live sp vm pair m r script len cap main alt s)
    (selection : CheckedArrives p s (Selected s.mem sp (r 27) vm
      (if len = 0 then r 10 else script) (if len = 0 then r 11 else len)
      (if len = 0 then r 12 else cap)))
    (env : Setup p live sp m) :
    CheckedArrives p s (AtCopyWith
      (tokenizer model vm (if len = 0 then r 10 else script)
        (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap))
      p live sp vm pair m r script len cap main alt) := by
  obtain ⟨⟨pc, rs, heap⟩, trace, addr, top, g, ptr, token, data, size, capacity, mem⟩ :=
    selection
  dsimp only at addr top g ptr token data size capacity mem
  subst pc heap
  obtain ⟨_, _, _, _, first, second, frame⟩ := h
  have ready := env.after frame.kept
  have image := ready.engine
  have engine := frame.engine
  have safe := engine.apart image.2.2.1
  obtain ⟨⟨pc, regs, out⟩, zero, dest, same, clear⟩ :=
    clearTokenizer image.1 image.2.1 safe engine.2.1 engine.2.2.1 token
  dsimp only at dest same clear
  subst pc regs out
  have stores : Framed s.mem (storeLE 88 s.mem (vm + 176) 0) vm 440 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have loaded := env.after (engine.preserved frame.kept stores)
  obtain ⟨t, tail, finish, sp', g', dst, mem⟩ := fillTokenizer loaded.engine.1 image.2.1 safe
    (engine.apart env.protectedFlag) env.flag loaded.disabled engine.2.1 engine.2.2.1 ptr
  refine ⟨t, trace.trans (zero.trans tail), finish, sp'.trans top, g'.trans g, dst, first,
    second, ?_⟩
  rw [mem, data, size, capacity]
  exact frame.written (tokenizer_framed _ _ _ _ _) (frame.bytes.token _ _ _)

/-- From the script index test the constructor installs the selected
tokenizer, then reaches the transaction copy with the saved state intact. -/
theorem AtTokenizer.initialize
    (h : AtTokenizer p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) :
    CheckedArrives p s (AtCopy p live sp vm pair m r script len cap main alt) :=
  AtTokenizerWith.initialize h (h.select env) env

end BtcLean.Impl.ISA.RV64.NewEngine
