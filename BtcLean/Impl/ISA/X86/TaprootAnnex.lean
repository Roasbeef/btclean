import BtcLean.Impl.ISA.X86.TaprootInput

/-!
  # The annex hash in the btcd BIP341 message on x86-64

  If the options hold an annex hash, the function appends its 32 bytes.

  Checked claims:
  * The message holds the hash of the annex exactly if there is an annex.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Stage p H sp g depth I start o
local notation "Ask" => fun (f back : Word) => At (Calls f back sp g)
local notation "fields" => located link q o v kind i start

/-- The function passes the slice from the options. -/
private theorem passAnnex (h : At (Runs (here + 1382) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) {a : List UInt8}
    (some : annex = some a) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteBase (here + 1413) fields cost size msg u ∧
        Sends o (readLE start (q + 8) 8) u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  have ptr := field env.user options.object 8 8 (by decide)
  have len := field env.user options.object 16 8 (by decide)
  have cap := field env.user options.object 24 8 (by decide)
  have slice := (options.annexed a some).2
  have total := slice.size
  have enough := slice.room
  rw [BitVec.add_assoc] at total enough
  have frame := h.seat.locals.frame
  x86_block text
  simp only [zeroAdd, run.stack, object, cell]
  rw [show readLE s.mem (q + 8) 8 = _ from frame.read ptr.2,
    show readLE s.mem (q + 16) 8 = _ from frame.read len.2,
    show readLE s.mem (q + 24) 8 = _ from frame.read cap.2]
  exact ⟨h.get env.user (by decide), ptr.1, len.1, cap.1, h.get env.user (by decide),
    below env.user frame env.push, by dsimp only; decide, _, .refl,
    asks h.seat env.push h.short (enters% run) (by decide), rfl, rfl, total, enough⟩

/-- The message holds the hash of the annex if there is one. -/
theorem Stage.annexed
    (h : At (Runs (if annex.isSome then here + 1382 else here + 1413) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (small : size + 32 ≤ most) (room : cost + fee ≤ H.room start)
    (next : ∀ t, At (Runs (here + 1413) sp g) fields (cost + fee) (size + 32)
      (msg ++ annexPart annex) t → Served p lib post t) : Served p lib post s := by
  rcases annex with _ | a
  · refine next s (?_ : At _ _ _ _ (msg ++ []) s)
    rw [List.append_nil]
    exact h.relax (fun _ => id) (by omega) (by omega)
  have slice := (env.inputs.options.annexed a rfl).2
  refine .block (passAnnex h env rfl) fun t ⟨ht, args⟩ => ?_
  exact ht.hash env args slice.span slice.bytes (of_decide_eq_true rfl) small room next

end BtcLean.Impl.ISA.X86.Taproot
