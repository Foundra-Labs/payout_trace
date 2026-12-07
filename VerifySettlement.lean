import FoundraSettlementProof

open Lean Foundra.SettlementProof

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "Usage: verify-settlement <settlement.json|->"
    return 2
  let decoded : Except String Settlement ← try
    let input ← if path = "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
    pure (Json.parse input >>= fromJson?)
  catch error =>
    pure (.error (toString error))
  match decoded with
  | .error error =>
    IO.eprintln s!"Invalid settlement: {error}"
    return 2
  | .ok settlement =>
    let accepted := verifySettlement settlement
    let summary := Json.mkObj
      [("accepted", toJson accepted), ("claims", toJson settlement.claims.length),
        ("potLamports", toJson settlement.pot),
        ("endingVaultLamports", toJson (endingVault settlement.initialVault settlement.claims))]
    IO.println summary.compress
    return if accepted then 0 else 1
